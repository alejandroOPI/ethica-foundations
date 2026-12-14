"""Reproduce the staged edition from just the files in the Git index."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def check_links(root):
    for page in root.rglob("*.md"):
        for link in re.findall(r"\]\(([^)]+)\)", page.read_text(encoding="utf-8")):
            if link.startswith(("https://", "http://")):
                continue
            target = page.parent / link.split("#", 1)[0]
            if not target.exists():
                raise ValueError(f"Missing local target in {page.relative_to(root)}: {link}")


def check_edition(root):
    check_links(root)
    subprocess.run([sys.executable, "tools/test_premises.py"], cwd=root, check=True)
    generated = ("Ethica.html", "PROOFS.md", "writing/parts-i-ii.md")
    artifacts = {name: (root / name).read_bytes() for name in generated}
    subprocess.run([sys.executable, "tools/build.py"], cwd=root, check=True)
    subprocess.run([sys.executable, "tools/replicate.py"], cwd=root, check=True)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "examples/Extension.lean"],
                   cwd=root, check=True)
    for name, staged in artifacts.items():
        if (root / name).read_bytes() != staged:
            raise ValueError(f"{name} differs from the clean build. Check the staged inputs and output.")
    # Allow Playwright installed locally in the original checkout as well as NODE_PATH.
    modules = [str(ROOT / "node_modules"), os.environ.get("NODE_PATH")]
    env = dict(os.environ, NODE_PATH=os.pathsep.join(filter(None, modules)))
    subprocess.run(["node", "tools/test-explorer.cjs"], cwd=root, env=env, check=True)
    print("Clean build matched the staged explorer, ledger and premise inventory. Local Markdown links passed.")


if __name__ == "__main__":
    # Existing CI and older contributor commands pass this flag.
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-paper", action="store_true", help=argparse.SUPPRESS)
    parser.parse_args()
    with TemporaryDirectory(prefix="ethica-audit-") as directory:
        subprocess.run(["git", "checkout-index", "--all", "--prefix=" + directory + os.sep],
                       cwd=ROOT, check=True)
        check_edition(Path(directory))
