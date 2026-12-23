# frozen_string_literal: true

require "minitest/autorun"
require "rhapsode"
require "zlib"

# Set by `rake package`, whose run must not pick up a working tree.
if (home = ENV.fetch("RHAPSODE_GEM", nil))
  loaded = $LOADED_FEATURES.grep(/rhapsode(_rb)?\.[a-z]+\z/)
  stray = loaded.reject { |path| path.start_with?(File.realpath(home)) }
  abort "loaded outside the installed gem: #{stray}" unless loaded.size == 2 && stray.empty?
end

module Helper
  def refuse(code, **fields)
    error = assert_raises(Rhapsode::Error) { yield }
    assert_equal "ERR_RHAPSODE_#{code}", error.code
    assert_equal fields, fields.to_h { |name, _| [name, error.public_send(name)] }
    error
  end

  def golden(path)
    lines = File.readlines(File.expand_path(path, __dir__), chomp: true, encoding: "UTF-8")
    lines.grep_v(/\A#/).to_h { |line| line.split(" ", 2) }
  end

  def hex(frames)
    frames.transform_values { |frame| frame.unpack1("H*") }
  end

  def flip(frame)
    frame = frame.dup
    frame.setbyte(-1, frame.getbyte(-1) ^ 1)
    frame
  end
end
