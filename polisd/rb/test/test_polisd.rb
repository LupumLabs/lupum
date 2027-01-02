# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "socket"
require "tmpdir"
require "fileutils"
require_relative "../lib/polisd"

class PolisdGemTest < Minitest::Test
  def canonical(obj)
    Polisd::Wire.canonical_json(obj)
  end

  def with_private_dir
    dir = Dir.mktmpdir("pdrb-", "/tmp")
    File.chmod(0o700, dir)
    yield dir
  ensure
    FileUtils.rm_rf(dir) if dir
  end

  def start_mock_daemon(state_dir, responses, delay: 0.0)
    sock_path = File.join(state_dir, "serve.sock")
    server = UNIXServer.new(sock_path)
    received = []
    thread = Thread.new do
      responses.each do |reply|
        conn = server.accept
        begin
          received << conn.read
          sleep(delay) if delay > 0
          conn.write(reply) unless reply.nil?
        rescue Errno::EPIPE, Errno::ECONNRESET
          nil
        ensure
          conn.close
        end
      end
    ensure
      server.close
    end
    [server, received, thread, sock_path]
  end

  def test_constants_and_name_validation
    assert_equal "0.3.0", Polisd::VERSION
    assert_equal "polis.local.v2", Polisd::SCHEMA
    assert_equal 1 << 20, Polisd::MAX_REQUEST_BYTES
    assert_equal 4 << 20, Polisd::MAX_ANSWER_BYTES

    p = Polisd::Principal.new("coder-1.local:ok_0")
    assert_equal "coder-1.local:ok_0", p.value
    assert_equal p, Polisd::Principal.new("coder-1.local:ok_0")

    t = Polisd::Topic.new("release.notes")
    assert_equal "release.notes", t.value
    refute_includes t.inspect, "release.notes"

    k = Polisd::Idempotency.new("k" * 128)
    assert_equal 128, k.value.bytesize
    refute_includes k.inspect, "kkkk"

    ["", "Upper", "has space", "a/b", "a\nb"].each do |bad|
      err_p = assert_raises(Polisd::ProtocolError) { Polisd::Principal.new(bad) }
      assert_equal :principal, err_p.code
      assert_raises(Polisd::ProtocolError) { Polisd::Topic.new(bad) }
      err_k = assert_raises(Polisd::ProtocolError) { Polisd::Idempotency.new(bad) }
      assert_equal :identity, err_k.code
    end

    assert_raises(Polisd::ProtocolError) { Polisd::Principal.new("x" * 65) }
    assert_raises(Polisd::ProtocolError) { Polisd::Topic.new("x" * 60) }
    assert_raises(Polisd::ProtocolError) { Polisd::Idempotency.new("x" * 129) }
  end

  def test_nice_handles_and_audience
    assert_equal(-20, Polisd::Nice::MIN)
    assert_equal 19, Polisd::Nice::MAX
    n = Polisd::Nice.new(-5)
    assert_equal(-5, n.to_i)
    assert_equal n, Polisd::Nice.parse("-5")
    assert_operator Polisd::Nice.new(-20), :<, Polisd::Nice.new(0)

    assert_raises(Polisd::ProtocolError) { Polisd::Nice.new(20) }
    assert_raises(Polisd::ProtocolError) { Polisd::Nice.new(-21) }
    assert_raises(Polisd::ProtocolError) { Polisd::Nice.parse(" 0") }

    tr = Polisd::ThreadRef.new("local:42")
    cur = Polisd::Cursor.new("c:10")
    assert_equal "local:42", tr.value
    assert_equal "c:10", cur.value
    refute_includes tr.inspect, "local:42"
    refute_includes cur.inspect, "c:10"

    all = Polisd::Audience.all
    assert all.all?
    assert all.includes?("anyone")

    scoped = Polisd::Audience.scoped(["zoe", Polisd::Principal.new("ada")])
    refute scoped.all?
    assert_equal %w[ada zoe], scoped.recipients.names
    assert scoped.includes?("ada")
    refute scoped.includes?("bob")
    assert_equal scoped, Polisd::Audience.from_csv("zoe,ada")

    assert_raises(Polisd::ProtocolError) { Polisd::Audience.scoped([]) }
    assert_raises(Polisd::ProtocolError) { Polisd::Audience.scoped(%w[ada ada]) }
  end

  def test_write_envelope_and_correlated_receipt_roundtrip
    note = Polisd::Write.note(to: "rival", topic: "build", body: "Ready?", nice: -3)
    retry_id = Polisd::Retry.key("build-42")
    env = note.prepare("maker", retry_id)
    expected = '{"as":"maker","effect":"write","key":"build-42","payload":{"body":"Ready?","nice":-3,"to":["rival"],"topic":"build"},"requires":["core.priority"],"schema":"polis.local.v2","verb":"post"}'
    assert_equal expected, env.encode
    assert_equal "post", env.verb
    assert_equal "write", env.effect
    assert_equal ["core.priority"], env.requires
    refute_includes env.inspect, "Ready?"

    decoded = Polisd::Envelope.decode(expected)
    assert_equal env, decoded
    assert_equal note, Polisd::Write.decode(decoded)

    done_bytes = canonical(
      {
        "schema" => "polis.local.v2",
        "priority" => -3,
        "ok" => {
          "done" => {
            "thread" => "local:9",
            "entry" => 1,
            "state" => "note",
            "kairos" => 7,
            "faults" => ["secondary warn"]
          }
        }
      }
    )
    reply = Polisd::Reply.decode(env, done_bytes)
    assert_equal :done, reply.kind
    assert_equal "local:9", reply.receipt.thread
    assert_equal 1, reply.receipt.entry
    assert reply.receipt.sealed?
    assert_equal ["secondary warn"], reply.receipt.faults
    refute_includes reply.receipt.inspect, "secondary warn"

    bad_priority = canonical(
      {
        "schema" => "polis.local.v2",
        "priority" => 0,
        "ok" => {
          "done" => {
            "thread" => "local:9",
            "entry" => 1,
            "state" => "note",
            "kairos" => 0
          }
        }
      }
    )
    err = assert_raises(Polisd::ProtocolError) { Polisd::Reply.decode(env, bad_priority) }
    assert_equal :answer, err.code

    # Non-canonical JSON key order is rejected fail-closed.
    non_canonical = '{"verb":"capabilities","schema":"polis.local.v2","requires":[],"payload":{},"effect":"read","as":"maker"}'
    enc_err = assert_raises(Polisd::ProtocolError) { Polisd::Envelope.decode(non_canonical) }
    assert_equal :encoding, enc_err.code
  end

  def test_query_extension_and_refusal_codecs
    q = Polisd::Query.inbox(
      only: [Polisd::Principal.new("ada"), Polisd::ThreadRef.new("local:1")],
      min: :ask,
      notices: true,
      receipt: true
    )
    env = q.prepare("coder")
    assert_equal ["core.announce.read", "core.priority.read"], env.requires
    assert_equal q, Polisd::Query.decode(env)

    caps = Polisd::Capabilities.new(["core.announce.read", "core.priority.read"])
    assert caps.supports?(env)
    assert caps.include?("core.priority.read")
    assert_equal 2, caps.length

    ext = Polisd::Extension.for_verb("status", "polis.docket.status", "read")
                           .with_requirement("core.announce.read")
    assert_equal "status", ext.verb
    assert_equal ["core.announce.read", "polis.docket.status"], ext.requires
    ext_env = Polisd::Envelope.for_extension("coder", ext, { "notices" => true })
    assert_equal ext_env, Polisd::Envelope.decode(ext_env.encode, slots: [ext])
    op_err = assert_raises(Polisd::ProtocolError) { Polisd::Envelope.decode(ext_env.encode) }
    assert_equal :operation, op_err.code

    ref = Polisd::Refusal.new("busy", "try again soon")
    rep = Polisd::Reply.decode(env, ref.encode)
    assert_equal :refused, rep.kind
    assert_equal ref, rep.refusal

    # Exact pre-admission v1 early refusal is recognized.
    early = '{"error":{"code":"busy","text":"the daemon has too much to do; try again"},"schema":"polis.local.v1"}'
    early_rep = Polisd::Reply.decode(env, early)
    assert_equal :refused, early_rep.kind
    assert_equal "busy", early_rep.refusal.code

    # Query.inspect with zero args preserves Ruby class inspect.
    assert_equal "Polisd::Query", Polisd::Query.inspect
    insp = Polisd::Query.inspect(thread: "local:1", tail: 10)
    assert_equal :inspect, insp.kind
  end

  def test_all_write_and_query_variants_and_replay_correlation
    req_id = Polisd::Retry.request("22" * 16)
    key_id = Polisd::Retry.key("k-1")

    ack = Polisd::Write.ack(thread: "local:1", reply: 3, body: "acknowledged")
    assert_equal ack, Polisd::Write.decode(ack.prepare("coder", key_id))

    hb = Polisd::Write.heartbeat(body: "still alive", thread: "local:1")
    assert_equal hb, Polisd::Write.decode(hb.prepare("coder", req_id))

    read_w = Polisd::Write.read(inbox: 77)
    read_env = read_w.prepare("coder", req_id)
    assert_equal read_w, Polisd::Write.decode(read_env)
    assert_equal :read, Polisd::Reply.decode(read_env, canonical({ "schema" => "polis.local.v2", "ok" => { "read" => {} } })).kind
    id_err = assert_raises(Polisd::ProtocolError) { read_w.prepare("coder", key_id) }
    assert_equal :identity, id_err.code

    ann = Polisd::Write.announce(topic: "status", audience: Polisd::Audience.all, body: "deploy live", nice: -1, for_seconds: 60)
    assert_equal ann, Polisd::Write.decode(ann.prepare("coder", key_id))

    clr = Polisd::Write.clear(topic: "status", thread: "local:1", source: 3)
    clr_env = clr.prepare("coder", key_id)
    assert_equal clr, Polisd::Write.decode(clr_env)
    clr_reply = Polisd::Reply.decode(
      clr_env,
      canonical({ "schema" => "polis.local.v2", "priority" => "ack", "ok" => { "done" => { "thread" => "local:1", "entry" => 4, "state" => "closed", "kairos" => 2 } } })
    )
    assert_equal :done, clr_reply.kind

    rc_env = Polisd::Query.resolve_clear(key: "k-1", topic: "status").prepare("coder")
    rc_reply = Polisd::Reply.decode(
      rc_env,
      canonical({ "schema" => "polis.local.v2", "ok" => { "clear_target" => { "thread" => "local:1", "topic" => "status", "source" => 3 } } })
    )
    assert_equal :clear_target, rc_reply.kind
    assert_equal({ "thread" => "local:1", "entry" => 3 }, rc_reply.clear_target.to_h)

    assert_equal :board, Polisd::Query.decode(Polisd::Query.board(topic: "status", expired: true, seals: true, before: "c:1").prepare("coder")).kind
    assert_equal :inspect, Polisd::Query.decode(Polisd::Query.inspect_thread(thread: "local:1", tail: 5, seals: true).prepare("coder")).kind
    assert_equal %w[core.announce.wait core.priority.read], Polisd::Query.inbox(delivery: :pending, receipt: true).prepare("coder").requires
    watch_env = Polisd::Query.watch(focus: true, urgent: true).prepare("coder")
    assert_equal "stream", watch_env.effect
    assert_equal :watch, Polisd::Query.decode(watch_env).kind
    assert_equal :resume, Polisd::Query.decode(Polisd::Query.resume(max_bytes: 1024, thread: "local:1").prepare("coder")).kind

    post_env = Polisd::Write.post(thread: "local:1", body: "hello", reply: 3).prepare("coder", req_id)
    replayed = Polisd::Reply.decode(
      post_env,
      canonical(
        {
          "schema" => "polis.local.v2",
          "priority" => 0,
          "replayed" => "22" * 16,
          "ok" => {
            "done" => {
              "thread" => "local:1",
              "entry" => 4,
              "state" => "closed",
              "kairos" => 0,
              "duplicate" => true
            }
          }
        }
      )
    )
    assert replayed.receipt.duplicate?
  end

  def test_unix_door_and_client_loopback_end_to_end
    with_private_dir do |state_dir|
      st = File.stat(state_dir)
      expected_prefix = "#{st.dev}:#{st.ino} "

      caps_reply = "#{canonical({ "schema" => "polis.local.v2", "ok" => { "capabilities" => %w[core.announce core.priority core.priority.read] } })}\n"
      inbox_reply = "#{canonical({ "schema" => "polis.local.v2", "ok" => { "inbox" => { "cursor" => "c:10", "items" => [{ "thread" => "local:1", "entry" => 2 }], "list" => 1, "wake" => false } } })}\n"
      post_reply = "#{canonical({ "schema" => "polis.local.v2", "priority" => -5, "ok" => { "done" => { "entry" => 3, "kairos" => 6, "state" => "note", "thread" => "local:1" } } })}\n"
      refusal_reply = "#{Polisd::Refusal.new("busy", "daemon busy").encode}\n"

      _srv, received, thread, _sock = start_mock_daemon(
        state_dir,
        [caps_reply, inbox_reply, post_reply, refusal_reply]
      )

      door = Polisd::UnixDoor.open(state_dir)
      Polisd::Client.connect(door, "coder", timeout: 5.0) do |client|
        assert_equal Polisd::Principal.new("coder"), client.caller
        assert client.capabilities.include?("core.priority")

        page = client.query(Polisd::Query.inbox, timeout: 5.0)
        assert_equal :data, page.kind
        assert_equal(
          {
            "cursor" => "c:10",
            "items" => [{ "entry" => 2, "thread" => "local:1" }],
            "list" => 1,
            "wake" => false
          },
          page.data
        )

        post = Polisd::Write.post(thread: "local:1", body: "Loopback verified", nice: -5)
        retry_id = Polisd::Retry.request("ab" * 16)
        done = client.write(post, retry_id, timeout: 5.0)
        assert_equal :done, done.kind
        assert_equal "local:1", done.receipt.thread
        assert_equal 3, done.receipt.entry

        ref_err = assert_raises(Polisd::RefusalError) { client.write(post, retry_id, timeout: 5.0) }
        assert_equal "busy", ref_err.code
        assert_equal "daemon busy", ref_err.text
      end

      thread.join(5)
      assert_equal 4, received.length
      %w[capabilities inbox post post].each_with_index do |verb, idx|
        raw = received[idx]
        assert raw.start_with?(expected_prefix), "missing dev:ino prefix"
        assert raw.end_with?("\n"), "missing trailing newline"
        parsed = JSON.parse(raw[expected_prefix.bytesize...-1])
        assert_equal "polis.local.v2", parsed["schema"]
        assert_equal "coder", parsed["as"]
        assert_equal verb, parsed["verb"]
      end
    end
  end

  def test_not_taken_vs_unanswered_and_directory_security_checks
    with_private_dir do |state_dir|
      # 1. Missing socket -> NotTakenError(fault: :offline).
      door = Polisd::UnixDoor.open(state_dir)
      offline = assert_raises(Polisd::NotTakenError) { door.listens(timeout: 1.0) }
      assert_kind_of Polisd::DeliveryError, offline
      assert offline.not_taken?
      refute offline.unanswered?
      assert_equal :offline, offline.fault

      # 2. Relaxed directory mode -> NotTakenError(fault: :identity).
      File.chmod(0o755, state_dir)
      mode_err = assert_raises(Polisd::NotTakenError) { Polisd::UnixDoor.open(state_dir) }
      assert_equal :identity, mode_err.fault
      File.chmod(0o700, state_dir)

      # 3. Symlinked final directory -> NotTakenError(fault: :identity).
      link = "#{state_dir}-link"
      File.symlink(state_dir, link)
      begin
        link_err = assert_raises(Polisd::NotTakenError) { Polisd::UnixDoor.open(link) }
        assert_equal :identity, link_err.fault
      ensure
        File.unlink(link)
      end

      # 4. Parent traversal / relative path -> NotTakenError(fault: :identity).
      assert_raises(Polisd::NotTakenError) { Polisd::UnixDoor.open("relative/state") }
      assert_raises(Polisd::NotTakenError) { Polisd::UnixDoor.open("#{state_dir}/../#{File.basename(state_dir)}") }

      # 5. Complete delimited request sent, peer drops without reply -> UnansweredError.
      _srv1, rec1, t1, sock1 = start_mock_daemon(state_dir, [nil])
      unans = assert_raises(Polisd::UnansweredError) { door.exchange('{"probe":true}', timeout: 2.0) }
      assert_kind_of Polisd::DeliveryError, unans
      assert unans.unanswered?
      refute unans.not_taken?
      assert_equal :protocol, unans.fault
      assert_equal :encoding, unans.protocol_code
      t1.join(5)
      assert_equal 1, rec1.length
      File.unlink(sock1) if File.exist?(sock1)

      # 6. Complete request delivered, reply stalls past timeout -> UnansweredError(:timeout).
      _srv2, rec2, t2, sock2 = start_mock_daemon(state_dir, ["ok\n"], delay: 0.35)
      to_err = assert_raises(Polisd::UnansweredError) { door.exchange('{"probe":true}', timeout: 0.05) }
      assert_equal :timeout, to_err.fault
      assert to_err.unanswered?
      t2.join(5)
      assert_equal 1, rec2.length
      File.unlink(sock2) if File.exist?(sock2)

      # 7. Zero deadline before handoff -> NotTakenError(:timeout).
      srv3 = UNIXServer.new(sock2)
      begin
        pre_to = assert_raises(Polisd::NotTakenError) { door.exchange('{"probe":true}', timeout: 0.0) }
        assert_equal :timeout, pre_to.fault
        assert pre_to.not_taken?
      ensure
        srv3.close
        File.unlink(sock2) if File.exist?(sock2)
      end

      door.close
    end
  end

  def test_same_uid_directory_replacement_is_rejected
    with_private_dir do |root|
      state = File.join(root, "state")
      Dir.mkdir(state, 0o700)
      door = Polisd::UnixDoor.open(state)

      File.rename(state, File.join(root, "old"))
      Dir.mkdir(state, 0o700)
      replacement = UNIXServer.new(File.join(state, "serve.sock"))
      begin
        err = assert_raises(Polisd::NotTakenError) { door.exchange('{"probe":true}', timeout: 1.0) }
        assert_equal :identity, err.fault
      ensure
        replacement.close
        door.close
      end
    end
  end

  def test_client_enforces_single_in_flight_request
    with_private_dir do |state_dir|
      caps_reply = "#{canonical({ "schema" => "polis.local.v2", "ok" => { "capabilities" => ["core.priority.read"] } })}\n"
      inbox_reply = "#{canonical({ "schema" => "polis.local.v2", "ok" => { "inbox" => { "cursor" => "c:1", "items" => [], "list" => 0, "wake" => false } } })}\n"

      sock_path = File.join(state_dir, "serve.sock")
      server = UNIXServer.new(sock_path)
      gate = Queue.new
      srv_thread = Thread.new do
        # First connection: capabilities
        c1 = server.accept
        c1.read
        c1.write(caps_reply)
        c1.close

        # Second connection: hold until test attempts concurrent call
        c2 = server.accept
        c2.read
        gate.pop
        c2.write(inbox_reply)
        c2.close
      ensure
        server.close
      end

      Polisd::Client.connect(state_dir, "coder", timeout: 5.0) do |client|
        first = Thread.new { client.query(Polisd::Query.inbox, timeout: 5.0) }
        sleep(0.05)
        busy = assert_raises(Polisd::NotTakenError) { client.query(Polisd::Query.inbox, timeout: 5.0) }
        assert_equal :busy, busy.fault
        gate << :go
        reply = first.value
        assert_equal :data, reply.kind
      end
      srv_thread.join(5)
    end
  end
end
