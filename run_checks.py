"""Execute the full reproducibility suite using the Python standard library."""
from pathlib import Path
import subprocess
import sys
import tempfile
import shutil

if sys.version_info < (3, 10) or not __debug__:
    raise SystemExit("Use Python 3.10+ with assertions enabled.")
root = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as work:
    # Preserve the repository, including any previous verification records.
    dest = Path(work)
    shutil.copytree(root / "checks", dest / "checks")
    shutil.copyfile(root / "ternary_cantor_quotients.tex", dest / "ternary_cantor_quotients.tex")
    for test in ("first_interval", "predecessors", "cycles", "two_parameters", "polynomials"):
        print("\n" + test + ".py", flush=True)
        subprocess.run([sys.executable, "-I", str(dest / "checks" / (test + ".py"))],
                       cwd=dest, check=True)
print("\nAll five verification programs passed.")
