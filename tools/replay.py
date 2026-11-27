"""Replay each theorem-bearing module in its own Lean kernel-checker process."""
from pathlib import Path
import subprocess


MODULES = (
    "GraphBurning.Model",
    "GraphBurning.SlaterOrder",
    "GraphBurning.LayeredPath",
    "GraphBurning.CherryTree",
    "GraphBurning.Results",
)


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    for module in MODULES:
        subprocess.run(["lake", "env", "leanchecker", "--verbose", module],
                       cwd=root, check=True)
