"""Check local README links and elaborate the Lean usage examples together."""

from pathlib import Path
import re
import subprocess
from urllib.parse import unquote, urlsplit


def main():
    root = Path(__file__).resolve().parents[1]
    text = (root / "README.md").read_text(encoding="utf-8")
    for target in re.findall(r"\]\(([^)\s]+)\)", text):
        url = urlsplit(target)
        if url.scheme or url.netloc or not url.path:
            continue
        path = root / unquote(url.path)
        if not path.exists():
            raise SystemExit(f"Missing README target {target}")
        lines = re.fullmatch(r"L(\d+)(?:-L(\d+))?", url.fragment)
        if lines:
            start, end = lines.groups()
            if not 1 <= int(start) <= int(end or start) <= len(path.read_text().splitlines()):
                raise SystemExit(f"Out-of-range README anchor {target}")
    examples = re.findall(r"^```lean\n(.*?)^```$", text, re.MULTILINE | re.DOTALL)
    if not examples:
        raise SystemExit("No Lean examples found")
    subprocess.run(
        ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", "--stdin"],
        cwd=root, input="\n".join(examples), text=True, check=True,
    )
    print(f"README local links and {len(examples)} Lean blocks passed.")


if __name__ == "__main__":
    main()
