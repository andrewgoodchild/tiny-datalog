"""The Lean proofs and the lessons that cite them agree.  Lean itself
checks the proofs, in CI (proofs/README.md); this needs no Lean."""

import glob
import os
import re
import unittest

from tests.helpers import HERE

PROOFS = os.path.join(HERE, "proofs", "Proofs")
# history, the neighbours, and memory: nothing new that a proof could settle
NO_PROOF = {0, 19, 24}
LINK = re.compile(r"\[`([^`]+)`\]\(\.\./proofs/Proofs/(\w+)\.lean\)")


def read(*path):
    with open(os.path.join(HERE, *path), encoding="utf-8") as fh:
        return fh.read()


class ProofTests(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        cls.files = {os.path.basename(f)[:-5]: read(f)
                     for f in glob.glob(os.path.join(PROOFS, "*.lean"))}
        cls.sections = {}
        for f in glob.glob(os.path.join(HERE, "lessons", "[0-9]*.md")):
            text = read(f)
            cls.sections[int(os.path.basename(f)[:2])] = re.findall(
                r"^## Proving it\n(.*?)(?=^## |\Z)(## Exercises)?", text,
                re.M | re.S)

    def test_each_lesson_has_one_paragraph_before_its_exercises(self):
        for n, found in sorted(self.sections.items()):
            with self.subTest(lesson=n):
                if n in NO_PROOF:
                    self.assertEqual(found, [])
                    continue
                (body, following), = found
                self.assertEqual(following, "## Exercises")
                self.assertNotIn("\n\n", body.strip())

    def test_cited_theorems_exist(self):
        for n, found in sorted(self.sections.items()):
            if n in NO_PROOF:
                continue
            cited = LINK.findall(found[0][0])
            for theorem, name in cited:
                with self.subTest(lesson=n, theorem=theorem):
                    self.assertRegex(
                        self.files[name],
                        r"(?m)^theorem %s[\s:]" % re.escape(theorem))
            # and at least one is this lesson's own
            self.assertTrue(
                any(re.search(r"^# Lesson %d:" % n, self.files[name], re.M)
                    for _, name in cited), "lesson %d" % n)

    def test_every_proof_file_is_cited(self):
        table = read("proofs", "README.md")
        for name, text in sorted(self.files.items()):
            with self.subTest(file=name):
                self.assertIn("(Proofs/%s.lean)" % name, table)
                if name != "Basic":
                    n = int(re.search(r"^# Lesson (\d+):", text, re.M)[1])
                    self.assertIn("/%s.lean)" % name, self.sections[n][0][0])

    def test_no_proof_has_a_hole(self):
        files = {**self.files, "Checker": read("proofs", "Checker.lean")}
        for name, text in sorted(files.items()):
            with self.subTest(file=name):
                self.assertNotRegex(
                    text, r"\b(sorry|admit|native_decide|unsafe)\b|^axiom\b")


if __name__ == "__main__":
    unittest.main()
