# frozen_string_literal: true

require "socket"

module Polisd
  # Validated single-line request body before transport framing.
  class Frame
    attr_reader :bytes

    def initialize(bytes)
      raise ProtocolError.new("expected a canonical JSON object", code: :encoding) unless bytes.is_a?(String)

      raw = bytes.b
      raise ProtocolError.new("wire budget exceeded", code: :limit) if raw.bytesize >= MAX_REQUEST_BYTES
      raise ProtocolError.new("expected a canonical JSON object", code: :encoding) if raw.empty? || raw.include?("\n".b)

      @bytes = raw.dup.freeze
      freeze
    end

    def inspect
      "Frame(#{@bytes.bytesize} bytes)"
    end
  end

  # Private local Unix-socket transport anchored to an open `0o700` state directory.
  class UnixDoor
    SOCKET_NAME = "serve.sock"
    MAX_SOCKET_PATH_BYTES = 103
    MAX_ADDRESS_BYTES = 42
    MAX_TIMEOUT_SECS = 86_400.0 * 365.0
    READ_CHUNK_BYTES = 16 * 1024

    def initialize(dir_io, path, socket_path)
      @dir_io = dir_io
      @path = path.freeze
      @socket_path = socket_path.freeze
      @mutex = Mutex.new
      @closed = false
    end
    private_class_method :new

    # Open and verify a private `0o700` state directory without creating it.
    def self.open(state_dir)
      raise NotTakenError.new("unverified endpoint", fault: :identity) unless state_dir.is_a?(String) && !state_dir.empty?
      raise NotTakenError.new("unverified endpoint", fault: :identity) if state_dir.include?("\0")
      raise NotTakenError.new("unverified endpoint", fault: :identity) unless state_dir.start_with?("/")

      parts = state_dir.split("/", -1)
      raise NotTakenError.new("unverified endpoint", fault: :identity) if parts.any? { |seg| seg == ".." }

      cleaned = state_dir.gsub(%r{/+}, "/")
      cleaned = cleaned.chomp("/") while cleaned.length > 1 && cleaned.end_with?("/")
      socket_path = cleaned == "/" ? "/#{SOCKET_NAME}" : "#{cleaned}/#{SOCKET_NAME}"
      if socket_path.bytesize > MAX_SOCKET_PATH_BYTES
        raise NotTakenError.new("unverified endpoint", fault: :identity)
      end

      begin
        lstat = File.lstat(cleaned)
      rescue Errno::ENOENT
        raise NotTakenError.new("daemon unavailable", fault: :offline)
      rescue Errno::ENOTDIR, Errno::ELOOP
        raise NotTakenError.new("unverified endpoint", fault: :identity)
      rescue SystemCallError => e
        raise NotTakenError.new(e.message, fault: :io, io_kind: classify_errno(e))
      end

      if lstat.symlink? || !lstat.directory?
        raise NotTakenError.new("unverified endpoint", fault: :identity)
      end

      flags = File::RDONLY | File::NOFOLLOW | File::NONBLOCK
      begin
        fd = IO.sysopen(cleaned, flags)
      rescue Errno::ENOENT
        raise NotTakenError.new("daemon unavailable", fault: :offline)
      rescue Errno::ENOTDIR, Errno::ELOOP
        raise NotTakenError.new("unverified endpoint", fault: :identity)
      rescue SystemCallError => e
        raise NotTakenError.new(e.message, fault: :io, io_kind: classify_errno(e))
      end

      dir_io = IO.for_fd(fd, autoclose: true)
      dir_io.close_on_exec = true
      door = new(dir_io, cleaned, socket_path)
      begin
        door.send(:verify_directory!)
      rescue StandardError
        dir_io.close unless dir_io.closed?
        raise
      end
      door
    end

    # Check reachability without delivering an application request.
    def listens(timeout: 5.0)
      deadline = self.class.deadline_from_timeout(timeout)
      @mutex.synchronize do
        raise NotTakenError.new("daemon unavailable", fault: :offline) if @closed

        sock, _addr = reach!(deadline)
        begin
          safe_close_write(sock)
          require_socket!
        ensure
          sock.close unless sock.closed?
        end
      end
      nil
    end

    # Send one validated line and return the reply bytes (without trailing newline).
    def exchange(frame, timeout: 5.0)
      validated = frame.is_a?(Frame) ? frame : Frame.new(frame)
      deadline = self.class.deadline_from_timeout(timeout)
      @mutex.synchronize do
        raise NotTakenError.new("daemon unavailable", fault: :offline) if @closed

        sock, address = reach!(deadline)
        begin
          if address.bytesize > MAX_ADDRESS_BYTES ||
             address.bytesize + validated.bytes.bytesize + 1 > MAX_ADDRESS_BYTES + MAX_REQUEST_BYTES
            raise NotTakenError.new("wire budget exceeded", fault: :protocol, protocol_code: :limit)
          end

          payload = +"#{address}#{validated.bytes}\n"
          payload.force_encoding(Encoding::BINARY)
          exchange_socket(sock, payload, deadline)
        ensure
          sock.close unless sock.closed?
        end
      end
    end

    # Release the pinned directory descriptor.
    def close
      @mutex.synchronize do
        return if @closed

        @closed = true
        @dir_io.close unless @dir_io.closed?
      end
      nil
    end

    def inspect
      "UnixDoor(..)"
    end

    def self.deadline_from_timeout(timeout)
      unless (timeout.is_a?(Integer) || timeout.is_a?(Float)) && timeout.finite? &&
             timeout >= 0.0 && timeout <= MAX_TIMEOUT_SECS
        raise ArgumentError, "timeout must be a finite number between 0 and #{MAX_TIMEOUT_SECS} seconds"
      end

      monotonic_now + timeout.to_f
    end

    def self.monotonic_now
      Process.clock_gettime(Process::CLOCK_MONOTONIC)
    end

    def self.classify_errno(err)
      case err
      when Errno::ENOENT then :not_found
      when Errno::EACCES, Errno::EPERM then :permission_denied
      when Errno::ECONNREFUSED then :connection_refused
      when Errno::ECONNRESET then :connection_reset
      when Errno::ECONNABORTED then :connection_aborted
      when Errno::ENOTCONN then :not_connected
      when Errno::EPIPE then :broken_pipe
      when Errno::EAGAIN, Errno::EWOULDBLOCK then :would_block
      when Errno::ETIMEDOUT then :timed_out
      when Errno::EINTR then :interrupted
      else :other
      end
    end

    private

    def verify_directory!
      st = @dir_io.stat
      if !st.directory? || st.uid != Process.euid || (st.mode & 0o5777) != 0o700
        raise NotTakenError.new("unverified endpoint", fault: :identity)
      end

      begin
        current = File.lstat(@path)
      rescue Errno::ENOENT, Errno::ENOTDIR, Errno::ELOOP
        raise NotTakenError.new("unverified endpoint", fault: :identity)
      rescue SystemCallError => e
        raise NotTakenError.new(e.message, fault: :io, io_kind: self.class.classify_errno(e))
      end

      if current.symlink? || !current.directory? || current.dev != st.dev || current.ino != st.ino
        raise NotTakenError.new("unverified endpoint", fault: :identity)
      end

      st
    end

    def require_socket!
      verify_directory!
      begin
        entry = File.lstat(@socket_path)
      rescue Errno::ENOENT
        raise NotTakenError.new("daemon unavailable", fault: :offline)
      rescue Errno::ENOTDIR, Errno::ELOOP
        raise NotTakenError.new("unverified endpoint", fault: :identity)
      rescue SystemCallError => e
        raise NotTakenError.new(e.message, fault: :io, io_kind: self.class.classify_errno(e))
      end

      if entry.symlink? || !entry.socket? || entry.uid != Process.euid
        raise NotTakenError.new("unverified endpoint", fault: :identity)
      end

      true
    end

    def reach!(deadline)
      st = verify_directory!
      address = "#{st.dev}:#{st.ino} ".b
      sock = nil
      loop do
        require_socket!
        if self.class.monotonic_now >= deadline
          raise NotTakenError.new("deadline expired", fault: :timeout)
        end

        begin
          sock = connect_nonblocking(@socket_path, deadline)
          break
        rescue Errno::EINTR
          next
        rescue Errno::ENOENT
          remaining = deadline - self.class.monotonic_now
          raise NotTakenError.new("deadline expired", fault: :timeout) if remaining <= 0

          sleep([0.02, remaining].min)
          next
        rescue Errno::ECONNREFUSED
          require_socket!
          raise NotTakenError.new("daemon unavailable", fault: :offline)
        rescue Errno::EAGAIN, Errno::EWOULDBLOCK
          raise NotTakenError.new("endpoint busy", fault: :busy)
        rescue SystemCallError => e
          raise NotTakenError.new(e.message, fault: :io, io_kind: self.class.classify_errno(e))
        end
      end

      unless same_user?(sock)
        safe_close_write(sock)
        sock.close unless sock.closed?
        raise NotTakenError.new("unverified endpoint", fault: :identity)
      end
      begin
        require_socket!
      rescue StandardError
        safe_close_write(sock)
        sock.close unless sock.closed?
        raise
      end
      [sock, address]
    end

    def connect_nonblocking(path, deadline)
      sock = Socket.new(Socket::AF_UNIX, Socket::SOCK_STREAM, 0)
      sock.close_on_exec = true
      addr = Socket.sockaddr_un(path)
      result = sock.connect_nonblock(addr, exception: false)
      if result == :wait_writable
        remaining = deadline - self.class.monotonic_now
        if remaining <= 0 || IO.select(nil, [sock], nil, remaining).nil?
          sock.close
          raise NotTakenError.new("deadline expired", fault: :timeout)
        end
        err_code = sock.getsockopt(Socket::SOL_SOCKET, Socket::SO_ERROR).int
        unless err_code.zero?
          sock.close
          raise SystemCallError.new("connect", err_code)
        end
      end
      sock
    rescue StandardError
      sock.close if sock && !sock.closed?
      raise
    end

    def same_user?(sock)
      if sock.respond_to?(:getpeereid)
        euid, _egid = sock.getpeereid
        euid == Process.euid
      elsif Socket.const_defined?(:SO_PEERCRED)
        _pid, uid, _gid = sock.getsockopt(Socket::SOL_SOCKET, Socket::SO_PEERCRED).data.unpack("i3")
        uid == Process.euid
      else
        false
      end
    rescue SystemCallError
      false
    end

    def safe_close_write(sock)
      sock.close_write
    rescue IOError, SystemCallError
      nil
    end

    def exchange_socket(sock, payload, deadline)
      send_error = send_all(sock, payload, deadline)
      safe_close_write(sock)
      answer, recv_error = receive_all(sock, deadline)
      return answer if recv_error.nil?

      if send_error
        raise NotTakenError.new(
          send_error[:message],
          fault: send_error[:fault],
          protocol_code: send_error[:protocol_code],
          io_kind: send_error[:io_kind]
        )
      end

      raise UnansweredError.new(
        recv_error[:message],
        fault: recv_error[:fault],
        protocol_code: recv_error[:protocol_code],
        io_kind: recv_error[:io_kind]
      )
    end

    def send_all(sock, payload, deadline)
      offset = 0
      total = payload.bytesize
      while offset < total
        remaining = deadline - self.class.monotonic_now
        if remaining <= 0
          return { fault: :timeout, message: "deadline expired" }
        end

        chunk = offset.zero? ? payload : payload.byteslice(offset, total - offset)
        written = sock.write_nonblock(chunk, exception: false)
        case written
        when :wait_writable
          ready = IO.select(nil, [sock], nil, remaining)
          return { fault: :timeout, message: "deadline expired" } if ready.nil?
        when 0
          return { fault: :io, io_kind: :write_zero, message: "write zero" }
        else
          offset += written
        end
      end
      nil
    rescue Errno::EINTR
      retry
    rescue SystemCallError => e
      { fault: :io, io_kind: self.class.classify_errno(e), message: e.message }
    end

    def receive_all(sock, deadline)
      answer = +"".b
      loop do
        remaining = deadline - self.class.monotonic_now
        if remaining <= 0
          return [nil, { fault: :timeout, message: "deadline expired" }]
        end

        begin
          chunk = sock.read_nonblock(READ_CHUNK_BYTES, exception: false)
        rescue Errno::EINTR
          next
        rescue Errno::ECONNRESET
          return [nil, { fault: :io, io_kind: :connection_reset, message: "connection reset" }] unless answer.end_with?("\n".b)

          break
        rescue SystemCallError => e
          return [nil, { fault: :io, io_kind: self.class.classify_errno(e), message: e.message }]
        end

        case chunk
        when :wait_readable
          ready = IO.select([sock], nil, nil, remaining)
          return [nil, { fault: :timeout, message: "deadline expired" }] if ready.nil?
        when nil
          break
        else
          if chunk.bytesize > MAX_ANSWER_BYTES - answer.bytesize
            return [nil, { fault: :protocol, protocol_code: :limit, message: "wire budget exceeded" }]
          end

          answer << chunk
        end
      end

      unless answer.end_with?("\n".b)
        return [nil, { fault: :protocol, protocol_code: :encoding, message: "expected a canonical JSON object" }]
      end

      answer.chop!
      if answer.empty? || answer.include?("\n".b)
        return [nil, { fault: :protocol, protocol_code: :encoding, message: "expected a canonical JSON object" }]
      end

      [answer.force_encoding(Encoding::UTF_8), nil]
    end
  end

  # Synchronous deadline-bounded client enforcing one owner and one in-flight request.
  class Client
    attr_reader :caller, :capabilities

    def initialize(door, caller, capabilities)
      @door = door
      @caller = caller
      @capabilities = capabilities
      @mutex = Mutex.new
      @in_flight = false
      @closed = false
    end
    private_class_method :new

    # Connect to a `UnixDoor` or private state directory path and discover capabilities.
    def self.connect(door_or_path, caller, timeout: 5.0)
      principal = Principal.coerce(caller)
      deadline = UnixDoor.deadline_from_timeout(timeout)
      owned = !door_or_path.is_a?(UnixDoor)
      door = owned ? UnixDoor.open(door_or_path) : door_or_path

      begin
        hello = Query.capabilities.prepare(principal)
        reply = exchange_envelope(door, hello, deadline)
        unless reply.kind == :capabilities && reply.capabilities
          raise UnansweredError.new("unexpected reply", fault: :protocol, protocol_code: :answer)
        end

        client = new(door, principal, reply.capabilities)
      rescue StandardError
        door.close if owned
        raise
      end

      if block_given?
        begin
          yield client
        ensure
          client.close
        end
      else
        client
      end
    end

    # Submit an original or retried `Envelope` within `timeout` seconds.
    def submit(envelope, timeout: 5.0)
      raise ProtocolError.new("expected Envelope", code: :envelope) unless envelope.is_a?(Envelope)

      deadline = UnixDoor.deadline_from_timeout(timeout)
      with_exclusive_flight do
        raise ProtocolError.new("invalid principal", code: :principal) unless envelope.caller == @caller

        @capabilities.supports!(envelope)
        if envelope.extension.nil?
          if envelope.effect == "write"
            Write.decode(envelope)
          else
            Query.decode(envelope)
          end
        end

        frame = Frame.new(envelope.encode)
        if UnixDoor.monotonic_now >= deadline
          raise NotTakenError.new("deadline expired", fault: :timeout)
        end

        @capabilities = Capabilities.new if envelope.verb == "capabilities"
        reply = self.class.send(:exchange_prepared, @door, envelope, frame, deadline)
        @capabilities = reply.capabilities if reply.kind == :capabilities && reply.capabilities
        reply
      end
    end

    # Execute a typed `Query` within `timeout` seconds.
    def query(query_obj, timeout: 5.0)
      raise ProtocolError.new("expected Query", code: :operation) unless query_obj.is_a?(Query)

      submit(query_obj.prepare(@caller), timeout: timeout)
    end

    # Execute a typed `Write` with caller-owned `Retry` identity within `timeout` seconds.
    def write(write_obj, identity, timeout: 5.0)
      raise ProtocolError.new("expected Write", code: :operation) unless write_obj.is_a?(Write)

      submit(write_obj.prepare(@caller, identity), timeout: timeout)
    end

    # Close this client and release its `UnixDoor`.
    def close
      @mutex.synchronize do
        raise NotTakenError.new("endpoint busy", fault: :busy) if @in_flight
        return if @closed

        @closed = true
      end
      @door.close
      nil
    end

    def inspect
      "Client(capabilities=#{@capabilities.length})"
    end

    def self.exchange_envelope(door, envelope, deadline)
      frame = Frame.new(envelope.encode)
      if UnixDoor.monotonic_now >= deadline
        raise NotTakenError.new("deadline expired", fault: :timeout)
      end

      exchange_prepared(door, envelope, frame, deadline)
    end
    private_class_method :exchange_envelope

    def self.exchange_prepared(door, envelope, frame, deadline)
      remaining = [deadline - UnixDoor.monotonic_now, 0.0].max
      raw = door.exchange(frame, timeout: remaining)
      if UnixDoor.monotonic_now >= deadline
        raise UnansweredError.new("deadline expired", fault: :timeout)
      end

      reply = begin
        Reply.decode(envelope, raw)
      rescue ProtocolError => e
        raise UnansweredError.new(e.message, fault: :protocol, protocol_code: e.code)
      end
      raise RefusalError.new(reply.refusal) if reply.kind == :refused

      reply
    end
    private_class_method :exchange_prepared

    private

    def with_exclusive_flight
      @mutex.synchronize do
        raise NotTakenError.new("daemon unavailable", fault: :offline) if @closed
        raise NotTakenError.new("endpoint busy", fault: :busy) if @in_flight

        @in_flight = true
      end
      begin
        yield
      ensure
        @mutex.synchronize { @in_flight = false }
      end
    end
  end
end
