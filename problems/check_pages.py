"""Check the illustrated index, relative links, and reproducibility of each figure."""
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from xml.etree import ElementTree

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
INDEX = ROOT / "README.md"
FIGURES = HERE / "figures"
INPUTS = ["chess/HexQueens/witnesses.txt", "chess/lean/Tours/count-values.txt",
          "chess/lean/HexQueens/NearFull.lean", "chess/lean/Uncrossed/Ten.lean",
          "chess/Uncrossed/classify.txt"]


def check_links(pages):
    # Check path spelling on case-insensitive filesystems too.
    targets = set()
    for page in pages:
        for target in re.findall(r"\]\(([^)\s]+)\)", page.read_text(encoding="utf-8")):
            name = target.partition("#")[0]
            if not name or name.startswith(("https://", "http://", "mailto:")):
                continue
            path = (page.parent / name).resolve()
            assert path.is_relative_to(ROOT) and path.exists(), (page.name, name)
            while path != ROOT:
                assert path.name in {p.name for p in path.parent.iterdir()}, (page.name, name)
                path = path.parent
            targets.add((page.parent / name).resolve())
    return targets


def regenerate():
    # Never overwrite an article or depend on an old copy of a generated file.
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        out = root / "problems"
        (out / "figures").mkdir(parents=True)
        for data in INPUTS:
            (root / data).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / data, root / data)
        for script in sorted(HERE.glob("generate_*.py")):
            shutil.copyfile(script, out / script.name)
            subprocess.run([sys.executable, "-B", "-X", "utf8", script.name], cwd=out, check=True)
        assert {p.name for p in (out / "figures").glob("*.svg")} == {
            p.name for p in FIGURES.glob("*.svg")
        }, "The generators and the published figure list disagree"
        for item in [*out.glob("*.md"), *(out / "figures").glob("*.svg")]:
            source = HERE / item.relative_to(out)
            assert source.read_text(encoding="utf-8") == item.read_text(encoding="utf-8"), (
                f"{source.name} differs from the regenerated version"
            )


def main():
    if not __debug__:
        sys.exit("Run Python with assertions enabled.")
    articles = sorted(HERE.glob("*.md"))
    index_links = check_links([INDEX])
    for article in articles:
        assert article in index_links, f"Missing from the index: {article.name}"
        text = article.read_text(encoding="utf-8")
        assert "(../README.md)" in text, f"Missing return link: {article.name}"
        assert re.search(r"!\[[^\]]+\]\(figures/[^)]+\.svg\)", text), article.name
    links = check_links(articles + [ROOT / "RookDirections.md", ROOT / "chess/README.md",
                                    ROOT / "chess/HexQueens/Growth.md",
                                    ROOT / "chess/lean/HexQueens/NearFull.md",
                                    ROOT / "chess/lean/Uncrossed/Dense.md",
                                    *(ROOT / "chess").glob("*/README.md")])
    figures = sorted(FIGURES.glob("*.svg"))
    for figure in figures:
        assert figure in links | index_links, f"Unused figure: {figure.name}"
        svg = ElementTree.parse(figure).getroot()
        assert svg.tag == "{http://www.w3.org/2000/svg}svg" and "viewBox" in svg.attrib, figure.name
    regenerate()
    print(f"Checked {len(articles)} articles, {len(figures)} figures and their local links.")


if __name__ == "__main__":
    main()
