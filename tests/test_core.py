"""The language: parsing, safety, stratification, comparisons, values, lint."""

import os
import sys
import tempfile
import unittest

from tiny_datalog import chase, containment, prolog
from tiny_datalog.datalog import (
    Atom, check_query_atom, DatalogError, explain, format_fact, Literal,
    match_answers, parse, parse_goal, ParseError, Program, read_program, Rule,
    run_program, SafetyError, StratificationError, validate, Var)
from tiny_datalog.engines import ENGINES
from tiny_datalog.incremental import IncrementalEngine
from tiny_datalog.magic import magic_query
from tiny_datalog.semantics import stable_models
from tiny_datalog.semiring import run_semiring
from tests.helpers import HERE, _run_datalog_cli, chain, load, query_atom


class ParserTests(unittest.TestCase):
    def test_facts_rules_comments(self):
        clauses = parse("""
            % a comment
            parent(tom, bob).   # another comment
            age(tom, 42).
            likes("Mary Jane", pizza).
            rainy.
            wet :- rainy.
            grand(X, Z) :- parent(X, Y), parent(Y, Z).
        """)
        self.assertEqual(len(clauses), 6)
        self.assertEqual(str(clauses[-1]),
                         "grand(X, Z) :- parent(X, Y), parent(Y, Z).")
        self.assertEqual(clauses[1].head.args[1].value, 42)
        self.assertEqual(clauses[2].head.args[0].value, "Mary Jane")

    def test_zero_arity_and_negation(self):
        engine = run_program("rainy. dry :- not rainy. wet :- rainy.")
        self.assertEqual(engine.rels["wet"], {()})
        self.assertEqual(engine.rels.get("dry", set()), set())


class SafetyTests(unittest.TestCase):
    def test_arity_mismatch(self):
        with self.assertRaises(SafetyError):
            run_program("p(a). p(a, b).")

    def test_unbound_head_variable(self):
        with self.assertRaises(SafetyError):
            run_program("q(a). p(X) :- q(Y).")

    def test_unbound_negated_variable(self):
        with self.assertRaises(SafetyError):
            run_program("q(a). p(X) :- q(X), not r(X, Y).")

    def test_nonground_fact(self):
        with self.assertRaises(SafetyError):
            run_program("p(X).")


class StratificationTests(unittest.TestCase):
    def test_win_move_rejected(self):
        with self.assertRaises(StratificationError) as cm:
            run_program("move(a, b). win(X) :- move(X, Y), not win(Y).")
        self.assertIn("win", str(cm.exception))
        self.assertIn(("win", "win", "not"), cm.exception.cycle)

    def test_negation_over_lower_stratum_ok(self):
        engine = run_program("""
            node(a). node(b). node(c). node(d).
            edge(a, b). edge(b, c).
            reach(a).
            reach(Y) :- reach(X), edge(X, Y).
            unreached(X) :- node(X), not reach(X).
        """)
        self.assertEqual(engine.rels["reach"], {("a",), ("b",), ("c",)})
        self.assertEqual(engine.rels["unreached"], {("d",)})
        strata = engine.program.strata
        self.assertLess(strata["reach"], strata["unreached"])


class QueryValidationTests(unittest.TestCase):
    def test_magic_query_rejects_structs_and_bad_arity(self):
        clauses = parse(load("reachability.dl"))
        with self.assertRaises(DatalogError):
            magic_query(clauses, query_atom("path(s(a), X)"))
        with self.assertRaises(DatalogError):
            magic_query(clauses, query_atom("path(a)"))

    def test_stable_models_with_mixed_constant_types(self):
        models = stable_models(parse("p(1). p(a). q(X) :- p(X), not r(X)."))
        self.assertEqual(len(models), 1)

    def test_float_exponent_round_trip(self):
        clauses = parse("p(0.00000001).")
        self.assertEqual(clauses[0].head.args[0].value, 1e-08)
        parse("q(1e-08).")  # printed exponent forms parse back


# ---------------------------------------------------------------------------
# Error reporting
#
# The tests above mostly assert *that* bad input is refused.  These assert
# what the refusal SAYS, because a rejection a reader cannot act on is
# barely better than a wrong answer: the message has to name the offending
# variable, predicate or line, and the CLI has to report it as a message
# with an exit code rather than as a traceback (test_cli.py).
# ---------------------------------------------------------------------------

class ParseErrorTests(unittest.TestCase):
    """The parser's three diagnostics, and the line numbers on them."""

    MALFORMED = [
        ("p(a)",            "expected dot"),      # no terminating period
        ("p(a.",            "expected rparen"),   # unclosed argument list
        ("p(f(a).",         "expected rparen"),   # unclosed nested term
        ("p(a) $ q(b).",    "unexpected character"),
        ('p("abc).',        "unexpected character"),   # unterminated string
        ("p(,).",           "expected a term"),
        ("p(X) :- .",       "expected ident"),    # empty body
        ("p(X) :- q(X),.",  "expected ident"),    # trailing comma
        (".",               "expected ident"),
        (":- .",            "expected ident"),    # empty constraint
        ("42(a).",          "expected ident"),    # number as predicate
    ]

    def test_malformed_programs_are_parse_errors(self):
        for text, fragment in self.MALFORMED:
            with self.subTest(program=text):
                with self.assertRaises(ParseError) as cm:
                    parse(text)
                self.assertIn(fragment, str(cm.exception))

    def test_every_parse_error_carries_a_line_number(self):
        for text, _ in self.MALFORMED:
            with self.subTest(program=text):
                with self.assertRaises(ParseError) as cm:
                    parse(text)
                self.assertRegex(str(cm.exception), r"^line \d+: ")

    def test_line_number_points_at_the_offending_line(self):
        # the whole value of a line number is that it is the RIGHT line
        for n in (1, 2, 5):
            text = "".join("p(c%d).\n" % i for i in range(n - 1)) + "r(a) $ ."
            with self.subTest(line=n):
                with self.assertRaises(ParseError) as cm:
                    parse(text)
                self.assertIn("line %d:" % n, str(cm.exception))

    def test_line_number_survives_comments_and_blank_lines(self):
        text = "% a comment\n\n# another\n\np(a) $ ."
        with self.assertRaises(ParseError) as cm:
            parse(text)
        self.assertIn("line 5:", str(cm.exception))

    def test_parse_error_is_a_datalog_error(self):
        # callers should be able to catch the whole family with one except
        with self.assertRaises(DatalogError):
            parse("p(a)")

    def test_goal_must_be_a_single_atom(self):
        for bad in ("p(X) :- q(X)", "p(a). q(b)"):
            with self.subTest(goal=bad):
                with self.assertRaises(ParseError) as cm:
                    parse_goal(bad)
                self.assertIn("single atom", str(cm.exception))

    def test_goal_accepts_a_trailing_period_or_not(self):
        self.assertEqual(str(parse_goal("p(X)")), str(parse_goal("p(X).")))


class SafetyMessageTests(unittest.TestCase):
    """Safety refusals name the thing that is wrong.  `unsafe rule` alone
    would leave a reader hunting; the variable and the rule do not."""

    def test_arity_mismatch_names_predicate_and_both_arities(self):
        with self.assertRaises(SafetyError) as cm:
            run_program("p(a). p(a, b).")
        msg = str(cm.exception)
        self.assertIn("p", msg)
        self.assertIn("1", msg)
        self.assertIn("2", msg)

    def test_unbound_head_variable_is_named(self):
        with self.assertRaises(SafetyError) as cm:
            run_program("q(a). p(X) :- q(Y).")
        msg = str(cm.exception)
        self.assertIn("X", msg)
        self.assertIn("positive", msg)
        self.assertIn("p(X) :- q(Y).", msg)   # and the rule it is in

    def test_unbound_negated_variable_names_variable_and_literal(self):
        with self.assertRaises(SafetyError) as cm:
            run_program("q(a). p(X) :- q(X), not r(X, Y).")
        msg = str(cm.exception)
        self.assertIn("Y", msg)
        self.assertIn("not r(X, Y)", msg)

    def test_nonground_fact_is_named(self):
        with self.assertRaises(SafetyError) as cm:
            run_program("p(X).")
        self.assertIn("not ground", str(cm.exception))
        self.assertIn("p(X).", str(cm.exception))

    def test_aggregate_variable_must_be_bound(self):
        with self.assertRaises(SafetyError) as cm:
            run_program("q(a). t(sum(Y)) :- q(X).")
        self.assertIn("Y", str(cm.exception))

    def test_one_aggregate_per_head(self):
        with self.assertRaises(SafetyError) as cm:
            run_program("p(a, 1). t(sum(X), sum(Y)) :- p(K, X), p(K, Y).")
        self.assertIn("at most one aggregate", str(cm.exception))

    def test_aggregate_needs_a_body(self):
        with self.assertRaises(SafetyError) as cm:
            run_program("t(k, sum(X)).")
        self.assertIn("needs a rule body", str(cm.exception))

    def test_weight_belongs_to_facts_only(self):
        # unreachable through the parser (`@` is only in the fact branch of
        # the grammar), so build the Rule directly -- validate() is public
        # API and incremental.py calls it with clauses it assembled itself
        rule = Rule(Atom("p", (Var("X"),)),
                    (Literal(Atom("q", (Var("X"),))),), weight=0.5)
        with self.assertRaises(SafetyError) as cm:
            validate([rule])
        self.assertIn("@ weight", str(cm.exception))

    def test_function_symbols_refused_with_reason_and_way_out(self):
        for text in ("p(f(a)).", "q(a). p(X) :- q(f(X))."):
            with self.subTest(program=text):
                with self.assertRaises(SafetyError) as cm:
                    run_program(text)
                msg = str(cm.exception)
                self.assertIn("function symbols are not Datalog", msg)
                self.assertIn("terminat", msg)   # why the ban exists
                self.assertIn("prolog.py", msg)  # and where to go instead

    def test_aggregate_over_non_numeric_values_says_so(self):
        with self.assertRaises(DatalogError) as cm:
            run_program('p(a, "x"). p(a, "y"). t(K, sum(V)) :- p(K, V).')
        msg = str(cm.exception)
        self.assertIn("sum", msg)
        self.assertIn("non-numeric", msg)


class StratificationMessageTests(unittest.TestCase):
    """A rejection here is a claim about the whole program, so it has to
    show the cycle it found rather than just naming a predicate."""

    def test_negative_cycle_is_shown_as_a_cycle(self):
        with self.assertRaises(StratificationError) as cm:
            run_program("move(a, b). win(X) :- move(X, Y), not win(Y).")
        msg = str(cm.exception)
        self.assertIn("not stratifiable", msg)
        self.assertIn("negation", msg)
        self.assertIn("win --not--> win", msg)

    def test_longer_cycle_is_shown_in_full(self):
        with self.assertRaises(StratificationError) as cm:
            run_program("base(a). p(X) :- base(X), not q(X). q(X) :- p(X).")
        msg = str(cm.exception)
        self.assertIn("-->", msg)
        self.assertIn("not", msg)
        for pred in ("p", "q"):
            self.assertIn(pred, msg)

    def test_cycle_through_three_predicates_reads_in_order(self):
        with self.assertRaises(StratificationError) as cm:
            run_program("base(a). p(X) :- base(X), not q(X)."
                        "q(X) :- r(X). r(X) :- p(X).")
        self.assertIn("p --not--> q --> r --> p.", str(cm.exception))
        self.assertEqual(cm.exception.cycle, [
            ("p", "q", "not"), ("q", "r", "+"), ("r", "p", "+")])

    def test_cycle_is_available_as_structured_data(self):
        # the message is for humans; `cycle` is for callers that want to
        # render or repair the program themselves
        with self.assertRaises(StratificationError) as cm:
            run_program("move(a, b). win(X) :- move(X, Y), not win(Y).")
        self.assertIn(("win", "win", "not"), cm.exception.cycle)

    def test_aggregation_cycle_says_aggregation_not_negation(self):
        with self.assertRaises(StratificationError) as cm:
            run_program("e(a, 1). c(X, sum(V)) :- e(X, V). e(X, V) :- c(X, V).")
        self.assertIn("aggregation", str(cm.exception))


class QueryErrorTests(unittest.TestCase):
    """Query atoms are user input too, and get the same treatment."""

    ARITY = {"p": 1}

    def test_arity_disagreement_reports_both(self):
        with self.assertRaises(SafetyError) as cm:
            check_query_atom(parse_goal("p(X, Y)"), self.ARITY)
        msg = str(cm.exception)
        self.assertIn("arity 2", msg)
        self.assertIn("arity 1", msg)

    def test_compound_term_in_query_points_at_prolog(self):
        with self.assertRaises(SafetyError) as cm:
            check_query_atom(parse_goal("p(f(X))"), self.ARITY)
        self.assertIn("prolog.py", str(cm.exception))

    def test_unknown_predicate_is_not_an_error(self):
        # an unknown predicate is a legitimate question with no answers,
        # not a malformed query -- the closed world says "no", not "huh?"
        check_query_atom(parse_goal("nosuch(X)"), self.ARITY)

    def test_query_arity_unchecked_without_a_program(self):
        check_query_atom(parse_goal("p(X, Y, Z)"))


class ReadProgramTests(unittest.TestCase):
    """A typo in a filename is the most common bad input of all, and it
    used to arrive as a FileNotFoundError traceback."""

    def test_missing_file(self):
        with self.assertRaises(DatalogError) as cm:
            read_program(os.path.join(HERE, "no-such-program.dl"))
        msg = str(cm.exception)
        self.assertIn("cannot read", msg)
        self.assertIn("no-such-program.dl", msg)
        self.assertIn("No such file", msg)

    def test_directory_instead_of_file(self):
        with self.assertRaises(DatalogError) as cm:
            read_program(os.path.join(HERE, "programs"))
        self.assertIn("Is a directory", str(cm.exception))

    def test_binary_file(self):
        with tempfile.NamedTemporaryFile(suffix=".dl", delete=False) as fh:
            fh.write(b"\x00\x01\xff\xfe not text at all \x80")
            path = fh.name
        try:
            with self.assertRaises(DatalogError) as cm:
                read_program(path)
            self.assertIn("not text", str(cm.exception))
        finally:
            os.unlink(path)

    def test_reads_a_real_program(self):
        text = read_program(os.path.join(HERE, "programs", "family.dl"))
        self.assertIn("parent", text)


class CoreReviewFixTests(unittest.TestCase):
    """Regressions from the adversarial review — core engine: anonymous variables, aggregate explain/why-not, CLI errors, printing."""

    def run_cli(self, text, *args):
        """Run datalog.main on a program text; (exit code, stdout, stderr)."""
        import contextlib, io
        from tiny_datalog.datalog import main
        fh = tempfile.NamedTemporaryFile("w", suffix=".dl", delete=False)
        fh.write(text)
        fh.close()
        self.addCleanup(os.unlink, fh.name)
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = main(list(args) + [fh.name])
        return code, out.getvalue(), err.getvalue()

    def test_anonymous_variable_cannot_collide_with_user_variable(self):
        e = run_program("q(a, b). r(c). p(X) :- q(X, _), r(_G1).")
        self.assertEqual(e.rels["p"], {("a",)})
        e = run_program("f(a, b). f(c, c).")
        self.assertEqual(len(match_answers(parse_goal("f(_, _G1)"),
                                           e.rels["f"])), 2)

    def test_anonymous_variable_prints_as_underscore(self):
        for text, msg in [
                ("q(a). r(a, b). p(X) :- q(X), not r(X, _).",
                 "variable _ of negated literal not r(X, _) is not bound"),
                ("p(_).", "fact is not ground: p(_)."),
                ("q(a). p(_) :- q(X).", "head variable _ is not bound")]:
            with self.assertRaises(SafetyError) as cm:
                Program(parse(text))
            self.assertIn(msg, str(cm.exception))
        self.assertEqual(str(parse_goal("f(A, _)")), "f(A, _)")
        self.assertTrue(parse_goal("f(_)").args[0].anonymous)
        self.assertFalse(parse_goal("f(_G1)").args[0].anonymous)

    def test_explain_checks_the_aggregate_value_and_base_facts(self):
        _, out, _ = self.run_cli("e(a, b). c(a, 99). "
                                 "c(X, count(Y)) :- e(X, Y).", "-e", "c(a, X)")
        self.assertIn("c(a, 99)   (base fact)", out)
        self.assertIn("c(a, 1)   [via c(X, count(Y))", out)
        _, out, _ = self.run_cli("e(a, b). big(a). c(X, count(Y)) :- e(X, Y). "
                                 "c(X, 100) :- big(X).", "-e", "c(a, 100)")
        self.assertIn("c(a, 100)   [via c(X, 100) :- big(X).]", out)

    def test_whynot_reports_the_actual_aggregate_value(self):
        _, out, _ = self.run_cli("e(a, b). c(X, count(Y)) :- e(X, Y).",
                                 "-e", "c(a, 5)")
        self.assertIn("the group exists, but its count is 1, not 5", out)
        _, out, _ = self.run_cli("e(a, b). c(X, count(Y)) :- e(X, Y).",
                                 "-e", "c(z, 5)")
        self.assertIn("no body solutions produce this group", out)

    def test_evaluation_errors_are_clean_in_every_mode(self):
        prog = "p(a). s(sum(X)) :- p(X)."
        for args in ([], ["-t"], ["--naive"], ["-q", "s(X)"],
                     ["-e", "s(X)"], ["-M", "-q", "s(X)"]):
            code, _, err = self.run_cli(prog, *args)
            self.assertEqual(code, 1, args)
            self.assertIn("error: cannot sum over", err)

    def test_explain_is_iterative_and_indexed(self):
        import time
        text = chain(1500) + "reach(n1). reach(Y) :- reach(X), edge(X, Y)."
        engine = run_program(text)
        t0 = time.perf_counter()
        lines = explain(engine, "reach", ("n1500",))   # no RecursionError
        self.assertLess(time.perf_counter() - t0, 5.0)
        self.assertEqual(len(lines), 2 * 1500 - 1)
        self.assertEqual(lines[1499].strip(), "reach(n1)   (base fact)")

    def test_end_of_input_is_named(self):
        with self.assertRaisesRegex(ParseError, "expected dot, got end of input"):
            parse("p(a)")
        self.assertEqual(str(parse_goal("q(a) % hi")), "q(a)")
        self.assertEqual(str(parse_goal("q(a). % hi")), "q(a)")

    def test_not_is_reserved(self):
        for text, msg in [("not(a).", "cannot name a predicate"),
                          ("p(not).", "reserved for negation"),
                          ("q(a). p(X) :- q(X), not(X).",
                           "negation, not a predicate")]:
            with self.assertRaisesRegex(ParseError, msg):
                parse(text)
        # a quoted "not" is an ordinary string, and prints back quoted
        self.assertEqual(format_fact("p", ("not",)), 'p("not").')

    def test_printed_facts_parse_back(self):
        for value in ['say "hi"', "it's", "not", "X", 1e16, -2.5]:
            text = format_fact("p", (value,))
            self.assertEqual(parse(text)[0].head.args[0].value, value, text)
        with self.assertRaisesRegex(ParseError, "1e400 is too large"):
            parse("p(1e400).")
        with self.assertRaisesRegex(DatalogError, "not a finite number"):
            run_program("p(1e308). p(1.5e308). s(sum(X)) :- p(X).")

    def test_query_rejects_weight_and_retraction(self):
        for q in ("q(X) @ 5", "q(a)~"):
            with self.assertRaisesRegex(ParseError, "plain atom"):
                parse_goal(q)

    def test_numbers_are_ascii_digits_only(self):
        with self.assertRaisesRegex(ParseError, "unexpected character"):
            parse("p(٣).")

    def test_models_still_reports_well_founded_when_search_too_big(self):
        # 29 candidate atoms were once too many to search; one model
        code, out, _ = self.run_cli(chain(30) + "r(X) :- edge(X, Y).", "-m")
        self.assertEqual(code, 0)
        self.assertIn("Stable models: 1\n", out)
        # nine independent choices are 512 models: too many to list
        code, out, _ = self.run_cli(
            "".join("p(c%d). " % i for i in range(9))
            + "q(X) :- p(X), not r(X). r(X) :- p(X), not q(X).", "-m")
        self.assertEqual(code, 0)
        self.assertIn("Stable models: search stopped (stable-model search "
                      "is limited to 256 models", out)
        self.assertIn("Well-founded model", out)

    def test_usage_names_the_invoked_program(self):
        import contextlib, io
        from tiny_datalog.datalog import main
        out = io.StringIO()
        old = sys.argv[0]
        sys.argv[0] = "/usr/bin/tiny-datalog"
        try:
            with contextlib.redirect_stdout(out), self.assertRaises(SystemExit):
                main(["-h"])
        finally:
            sys.argv[0] = old
        self.assertIn("usage: tiny-datalog ", out.getvalue())


# ---------------------------------------------------------------------------
# Comparisons, lint, and value safety (lessons 17, 23 and 24)
# ---------------------------------------------------------------------------

class ComparisonTests(unittest.TestCase):
    NUMS = "n(1). n(2). n(3). n(4)."

    def test_parse_and_print_round_trip(self):
        text = 'p(X) :- q(X, Y), X < Y, Y != 3, 2 <= X, X >= "a", X = b.'
        rule = parse(text)[0]
        self.assertEqual(str(rule), text.replace('"a"', "a"))
        self.assertEqual(parse(str(rule)), [rule])

    def test_comparisons_filter(self):
        e = run_program(self.NUMS + "lt(X, Y) :- n(X), n(Y), X < Y."
                        "ne(X, Y) :- n(X), n(Y), X != Y, Y = 4.")
        self.assertEqual(len(e.rels["lt"]), 6)
        self.assertEqual(e.rels["ne"], {(1, 4), (2, 4), (3, 4)})

    def test_inclusive_bounds_hold_at_equal_values(self):
        # every engine shares compare(), so the differential fuzzer
        # cannot see an off-by-one here: only known answers can
        e = run_program(self.NUMS + "w(a). w(b). w(c)."
                        "le(X) :- n(X), X <= 2. ge(X) :- n(X), X >= 3."
                        "lt(X) :- n(X), X < 2. gt(X) :- n(X), X > 3."
                        "sle(X) :- w(X), X <= b. sge(X) :- w(X), X >= b.")
        self.assertEqual(e.rels["le"], {(1,), (2,)})
        self.assertEqual(e.rels["ge"], {(3,), (4,)})
        self.assertEqual(e.rels["lt"], {(1,)})
        self.assertEqual(e.rels["gt"], {(4,)})
        self.assertEqual(e.rels["sle"], {("a",), ("b",)})
        self.assertEqual(e.rels["sge"], {("b",), ("c",)})

    def test_a_comparison_may_start_with_a_constant(self):
        # `b < X` is told from an atom `b(...)` by the token after `b`
        e = run_program("w(a). w(b). w(c). later(X) :- w(X), b < X."
                        "two(X) :- n(X), 2 = X. n(1). n(2).")
        self.assertEqual(e.rels["later"], {("c",)})
        self.assertEqual(e.rels["two"], {(2,)})

    def test_iso_dates_compare_as_text(self):
        e = run_program('d("2024-01-31"). d("2024-12-01"). d("2023-06-30").'
                        'after(D) :- d(D), D > "2024-01-01".')
        self.assertEqual(e.rels["after"], {("2024-01-31",), ("2024-12-01",)})

    def test_ordering_a_number_against_a_string_is_an_error(self):
        with self.assertRaisesRegex(DatalogError, "a number and the other a string"):
            run_program('v(1). v(a). p(X) :- v(X), X < 5.')
        # equality across kinds is merely false, not an error
        e = run_program('v(1). v(a). p(X) :- v(X), X != 1.')
        self.assertEqual(e.rels["p"], {("a",)})

    def test_comparison_variables_must_be_bound(self):
        with self.assertRaisesRegex(SafetyError, "variable Y of comparison X < Y"):
            run_program("n(1). p(X) :- n(X), X < Y.")

    def test_comparisons_cannot_be_negated(self):
        with self.assertRaisesRegex(ParseError, "flipping it"):
            parse("p(X) :- n(X), not X < 3.")

    def test_comparisons_stay_out_of_the_signature(self):
        e = run_program(self.NUMS + "p(X) :- n(X), X > 2.")
        self.assertEqual(set(e.program.arity), {"n", "p"})

    def test_every_engine_agrees_including_comparison_before_binder(self):
        text = (chain(6) + "path(X, Y) :- edge(X, Y)."
                "path(X, Z) :- edge(X, Y), path(Y, Z)."
                "far(X, Z) :- X < Z, Z != n3, path(X, Z).")
        clauses = parse(text)
        reference = run_program(text)
        for q in ("far(n1, Z)", "far(X, n5)", "far(X, Z)"):
            atom = query_atom(q)
            expected = set(match_answers(atom, reference.rels["far"]))
            for name, strategy in ENGINES.items():
                with self.subTest(engine=name, query=q):
                    self.assertEqual(strategy(clauses).answers(atom), expected)

    def test_semiring_comparisons_filter_without_weight(self):
        r = run_semiring("e(a, b) @ 2. e(b, c) @ 3. e(c, a) @ 1."
                         "p(X, Y) :- e(X, Y), X < Y."
                         "p(X, Z) :- e(X, Y), p(Y, Z), X < Z.", "minplus")
        self.assertEqual(r.value("p", ("a", "c")), 5)
        self.assertNotIn(("c", "a"), r.rels["p"])

    def test_incremental_with_comparisons_matches_recompute(self):
        text = (self.NUMS + "lt(X, Y) :- X < Y, n(X), n(Y)."
                "lt2(X, Z) :- lt(X, Y), lt(Y, Z).")
        for strategy in ("dred", "bf"):
            inc = IncrementalEngine(text)
            inc.insert("n(5).")
            inc.delete("n(2).", strategy=strategy)
            fresh = run_program(text.replace("n(2).", "") + "n(5).")
            self.assertEqual(inc.rels["lt2"], fresh.rels["lt2"], strategy)

    def test_stable_models_ground_comparisons_away(self):
        models = stable_models(parse(
            self.NUMS + "big(X) :- n(X), X > 2, not small(X)."
                        "small(X) :- n(X), X < 4, not big(X)."))
        self.assertEqual(len(models), 2)    # n(3) can go either way

    def test_explain_and_whynot_show_the_comparison(self):
        e = run_program(self.NUMS + "p(X) :- n(X), X > 2.")
        self.assertIn("3 > 2   (comparison)",
                      "\n".join(explain(e, "p", (3,))))
        from tiny_datalog.datalog import whynot
        self.assertIn("blocked at: 1 > 2 -- the comparison is false",
                      "\n".join(whynot(e, "p", (1,))))

    def test_modules_without_comparisons_refuse_them(self):
        text = "n(1). p(X) :- n(X), X > 0."
        with self.assertRaisesRegex(DatalogError, "prolog.py does not support"):
            prolog.load(text)
        with self.assertRaisesRegex(DatalogError, "chase does not support"):
            chase.Chase(parse(text))
        with self.assertRaisesRegex(DatalogError, "comparisons need different"):
            containment.minimise(parse("q(X) :- n(X), X > 0.")[0])


class LintTests(unittest.TestCase):
    def lint(self, text):
        from tiny_datalog.core import lint
        return lint(parse(text))

    def test_clean_program_is_quiet(self):
        self.assertEqual(self.lint(load("lending.dl")), [])

    def test_undefined_predicate_suggests_the_near_name(self):
        [w] = self.lint("suspended(kim). member(kim)."
                        "ok(P) :- member(P), not suspened(P).")
        self.assertIn("no fact or rule defines suspened/1", w)
        self.assertIn("did you mean suspended?", w)

    def test_missing_base_case_names_the_cycle(self):
        [w] = self.lint("par(a, b). anc(X, Y) :- par(X, Z), anc(Z, Y).")
        self.assertIn("anc can never hold", w)
        # a downstream casualty of a typo gets no second warning
        self.assertEqual(len(self.lint("p(a). q(X) :- r(X). s(X) :- q(X).")), 1)

    def test_recursion_with_a_base_case_is_quiet(self):
        # what can hold must spread through mutual recursion, whatever
        # order the rules are written in
        self.assertEqual(self.lint(
            "e(a). q(X) :- p(X). p(X) :- q(X). p(X) :- e(X)."), [])

    def test_negations_and_comparisons_cannot_make_a_rule_impossible(self):
        [w] = self.lint("e(a). p(X) :- q(X). q(X) :- p(X)."
                        "q(X) :- e(X), not z(X), X != b.")
        self.assertIn("no fact or rule defines z/1", w)

    def test_missing_base_case_names_the_whole_cycle(self):
        msg = ("warning: %s can never hold: every rule for it needs p or q "
               "first (no base case?)")
        self.assertEqual(
            self.lint("e(a). p(X) :- q(X). q(X) :- p(X), e(X)."),
            [msg % "p", msg % "q"])
        # p's negated call does not put p in q's cycle
        [w] = self.lint("e(a). p(X) :- e(X), not q(X). q(X) :- p(X), q(X).")
        self.assertTrue(w.endswith("needs q first (no base case?)"), w)

    def test_contradictory_comparisons(self):
        for body in ("X > 10, X < 5", "X < Y, Y < X", "X = 1, X = 2",
                     "X > Y, Y > X", 'X > "b", X < "a"',
                     "X != X", "X = Y, Y = Z, X != Z", 'X = 1, X = "a"',
                     "X <= Y, Y <= X, X < Y"):
            with self.subTest(body=body):
                [w] = self.lint("n(1, 2). p(X) :- n(X, Y), n(Z, Z), %s." % body)
                self.assertIn("so this rule can never fire", w)
        for body in ("X > 1, X < 5", "X <= Y, Y <= X", "X != Y, Y < 3",
                     "X >= Y, Y >= X", "X = Y, Y < 3"):
            with self.subTest(body=body):
                self.assertEqual(
                    self.lint("n(1, 2). p(X) :- n(X, Y), %s." % body), [])
        self.assertIn("constraint can never be violated",
                      self.lint("n(1, 2). :- n(X, Y), X < Y, Y < X.")[0])

    def test_cli_prints_warnings_to_stderr(self):
        code, out, err = _run_datalog_cli(self, "p(a). q(X) :- pp(X).")
        self.assertEqual(code, 0)
        self.assertIn("warning: no fact or rule defines pp/1", err)
        self.assertNotIn("warning", out)


class ValueSafetyTests(unittest.TestCase):
    """Values print as one quoted token each, whatever wrote them."""

    def test_python_facts_refuse_line_breaks_and_invisible_characters(self):
        for bad in ("two\nlines", "a\rb", "tab\there", "rtl‮override",
                    "zero​width", "both \"and' quotes"):
            with self.subTest(value=bad):
                with self.assertRaises(DatalogError):
                    run_program("", facts={"said": [(bad,)]})
        e = run_program("", facts={"said": [("It's fine",), ('say "hi"',),
                                            ("café ✓",)]})
        self.assertEqual(len(e.rels["said"]), 3)

    def test_program_strings_are_checked_with_a_line_number(self):
        with self.assertRaisesRegex(ParseError, "line 2: string contains U\\+202E"):
            parse('p(a).\np("x‮y").')
