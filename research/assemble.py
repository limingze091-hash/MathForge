"""Rebuild the single-file development while preserving the original source."""
from pathlib import Path
import sys, hashlib
root = Path(__file__).resolve().parent
base = root / "base" / "Directional72.lean"
assert hashlib.sha256(base.read_bytes()).hexdigest() == "e3ae1aa30731c05d784ac000795c7df91548828deef9efa3d87667ab7b69d59b"
names = "Slice Signs Disjoint Compress OrbitRows Average Families Optimize Boundary Residual Threshold Improve Descent Result".split()
parts = ["""/- MathForge | Direct compression and a descent for the equal four-cycle
  The original Directional72 development is followed by 14 extensions.
  For the new results search for "theorem covers_disk" or "theorem circleCore_iff_high".
  HighOverlapCore is an unsolved obligation here. No unrestricted proof is claimed.
-/""",base.read_text()]
imports = {"import "+n for n in names + ["Directional72"]}
for name in names:
    parts.append("\n/- ===== Extension: " + name + ".lean ===== -/")
    source = (root / "extensions" / (name+".lean")).read_text()
    parts.extend(line for line in source.splitlines()
                 if line not in imports and not line.startswith("import Mathlib."))
combined = "\n".join(parts)+"\n"
dest = root / "CircleCoreDirect.lean"
if "--check" in sys.argv:
    assert dest.read_text() == combined, "Combined source does not match the modules"
    print("Source comparison passed for the frozen base and all 14 extensions.")
else:
    dest.write_text(combined)
