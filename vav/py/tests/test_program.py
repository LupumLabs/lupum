import subprocess
import sys
import unittest
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from textwrap import dedent

from vav import Program


BOOL = "::core::primitive::bool"


def function(body, *parameters):
    inputs = ", ".join(f"{name}: {BOOL}" for name in parameters)
    return f"fn program({inputs}) -> {BOOL} {{\n    {body}\n}}"


class ProgramTests(unittest.TestCase):
    def test_rust_syntax_and_declaration_order(self):
        source = f"""
            /// A total Boolean function.
            pub const fn choose(guard: {BOOL}, yes: {BOOL}, no: {BOOL}) -> {BOOL} {{
                if guard && !no {{ (yes) }} else {{ no || yes }}
            }}
        """
        choose = Program.parse(source)
        self.assertEqual(choose.arity, 3)
        for guard, yes, no in product((False, True), repeat=3):
            self.assertIs(choose(guard, yes, no), yes if guard and not no else no or yes)

        second = Program.parse(function("selected", "unused", "selected"))
        self.assertIs(second(True, False), False)
        self.assertIs(second(False, True), True)

    def test_closed_and_maximum_arity(self):
        closed = Program.parse(function("true"))
        self.assertEqual(closed.arity, 0)
        self.assertIs(closed(), True)

        parameters = [f"arg{i}" for i in range(8)]
        eighth = Program.parse(function("arg7", *parameters))
        self.assertEqual(eighth.arity, 8)
        self.assertIs(eighth(True, True, True, True, True, True, True, False), False)
        self.assertIs(eighth(False, False, False, False, False, False, False, True), True)
        with self.assertRaisesRegex(ValueError, "at most eight parameters"):
            Program.parse(function("arg7", *parameters, "last"))

    def test_raw_and_normalized_parameter_identifiers(self):
        raw = Program.parse(function("r#return", "r#return"))
        self.assertIs(raw(True), True)
        normalized = Program.parse(function("café", "cafe\u0301"))
        self.assertIs(normalized(False), False)
        with self.assertRaisesRegex(ValueError, "duplicate parameter"):
            Program.parse(function("x", "x", "r#x"))

    def test_immutable_and_opaque(self):
        with self.assertRaises(TypeError):
            Program()
        with self.assertRaises(TypeError):
            class Derived(Program):
                pass

        program = Program.parse(function("true"))
        for name in ("arity", "term", "extra"):
            with self.subTest(name=name), self.assertRaises(AttributeError):
                setattr(program, name, None)

    def test_arguments_are_exact_positional_bools(self):
        class Truthy:
            def __bool__(self):
                raise AssertionError("called a non-bool's __bool__")

        keep = Program.parse(function("x", "x"))
        for bad in (0, 1, "yes", None, [True], Truthy()):
            with (
                self.subTest(bad=bad),
                self.assertRaisesRegex(TypeError, "Program expects a bool for input 1"),
            ):
                keep(bad)
        with self.assertRaises(TypeError):
            keep(x=True)
        with self.assertRaisesRegex(TypeError, "expected 1 Boolean inputs, received 0"):
            keep()
        with self.assertRaisesRegex(TypeError, "expected 1 Boolean inputs, received 2"):
            keep(Truthy(), True)

    def test_admission_refuses_other_rust_syntax(self):
        invalid = (
            ("fn plain() -> bool { true }", "expected ::core::primitive::bool"),
            (f"unsafe {function('true')}", "expected a safe"),
            ("#[allow(dead_code)]\n" + function("true"), "only documentation attributes"),
            (function("let value = true; value"), "without statements"),
            (function("callback()"), "unsupported Boolean expression"),
            (function("if true { true }"), "Boolean if requires else"),
            (function("return true"), "unsupported Boolean expression"),
            (function("true") + function("false"), "unexpected token"),
        )
        for source, message in invalid:
            with self.subTest(source=source), self.assertRaisesRegex(ValueError, message):
                Program.parse(source)

    def test_diagnostics_and_source_type(self):
        with self.assertRaises(TypeError):
            Program.parse(function("true").encode())
        with self.assertRaises(UnicodeEncodeError):
            Program.parse("\ud800")
        with self.assertRaisesRegex(ValueError, "token stream.*line 1, column 1"):
            Program.parse(")")
        with self.assertRaisesRegex(ValueError, "expected a function parameter.*line 2, column 5"):
            Program.parse(function("missing"))

    def test_utf8_source_bound_and_comments(self):
        class Source(str):
            def __len__(self):
                raise AssertionError("called __len__ on a str subclass")

        prefix = function("true /* nested /* { */ ) */") + " //"
        limit = 16 * 1024
        source = prefix + "é" * ((limit - len(prefix)) // 2)
        source += " " * (limit - len(source.encode()))
        self.assertIs(Program.parse(Source(source))(), True)
        for too_large in (Source(source + "é"), prefix + " " * limit):
            with self.assertRaisesRegex(ValueError, "16384 UTF-8 bytes"):
                Program.parse(too_large)

    def test_syntax_and_expression_bounds(self):
        self.assertIs(Program.parse(function("!" * 31 + "true"))(), False)
        invalid = (
            ("!" * 32 + "true", "Boolean expression exceeds depth 32"),
            ("!" * 63 + "true", "Boolean expression exceeds depth 32"),
            ("," * 1025, "syntax exceeds 1024 tokens or depth 32"),
            ('"' + "a" * 1024 + '"', "literal exceeds 1024 bytes"),
            ("return " * 59 + "true", "syntax exceeds 64 identifier tokens"),
        )
        for body, message in invalid:
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                Program.parse(function(body))

    def test_identifier_budget_at_boundary(self):
        parameters = [f"arg{i}" for i in range(8)]
        # The eight-input signature uses 37 identifier tokens.
        body = " || ".join(["arg7"] * 27)
        program = Program.parse(function(body, *parameters))
        self.assertIs(program(False, False, False, False, False, False, False, True), True)
        with self.assertRaisesRegex(ValueError, "syntax exceeds 64 identifier tokens"):
            Program.parse(function(body + " || arg7", *parameters))

    def test_delimiter_group_budget_at_boundary(self):
        # The parameter list and function body account for two groups.
        body = " && ".join(["(true)"] * 30)
        self.assertIs(Program.parse(function(body))(), True)
        source = function(body + " && (true)")
        with self.assertRaisesRegex(ValueError, "syntax exceeds 32 delimiter groups.*line 2"):
            Program.parse(source)

    def test_parse_near_limit_on_small_python_thread_stack(self):
        nested = function("(" * 30 + "true" + ")" * 30)
        over_limit = function(" && ".join(["(true)"] * 31))
        script = dedent(
            """
            import sys
            import threading
            from concurrent.futures import ThreadPoolExecutor
            from vav import Program

            def evaluate(source):
                return Program.parse(source)()

            try:
                threading.stack_size(128 * 1024)
            except (RuntimeError, ValueError):
                sys.exit(77)
            with ThreadPoolExecutor(max_workers=1) as pool:
                valid = "fn p() -> ::core::primitive::bool { true }"
                assert pool.submit(evaluate, valid).result() is True
                assert pool.submit(evaluate, sys.argv[1]).result() is True
                invalid = (
                    (valid.replace("true", "missing"), "expected a function parameter"),
                    (sys.argv[2], "syntax exceeds 32 delimiter groups"),
                )
                for source, message in invalid:
                    try:
                        pool.submit(Program.parse, source).result()
                    except ValueError as error:
                        assert message in str(error), error
                    else:
                        raise AssertionError("parse accepted invalid source")
            """
        )
        result = subprocess.run(
            [sys.executable, "-B", "-c", script, nested, over_limit],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        if result.returncode == 77:
            self.skipTest("requires a 128 KiB Python thread stack")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_program_is_independent_of_parse_thread(self):
        with ThreadPoolExecutor() as pool:
            program = pool.submit(Program.parse, function("!x", "x")).result()
        self.assertIs(program(False), True)
        self.assertIs(program(True), False)


if __name__ == "__main__":
    unittest.main()
