"""Launcher for the engine, which lives in tiny_datalog/datalog.py.

This file is deliberately three lines of delegation.  It sits at the
repo root so the lessons' `python3 datalog.py ...` commands run straight
from a checkout with nothing installed, and it is left out of the built
package — an install gets the `tiny-datalog` command instead.

It re-exports nothing but `main`, on purpose.  Were it to re-export the
AST classes too, `import datalog` and `import tiny_datalog.datalog`
would hand back two different module objects, and isinstance checks
across them would quietly fail — the double-import trap that this layout
exists to close.

The thirteen launchers beside this one (prolog.py, semiring.py,
tabling.py, slg.py, incremental.py, subsumption.py, containment.py,
defeasible.py, chase.py, foil.py, synthesis.py, diagnose.py,
mutation.py) follow the same pattern for the same reasons, each
standing in for its own `tiny-datalog-<name>` command.
"""

import sys

from tiny_datalog.datalog import main

if __name__ == "__main__":
    sys.exit(main())
