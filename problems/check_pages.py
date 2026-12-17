"""Check the scoreboard, source notes, local Markdown links and generated content."""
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
SCOREBOARD = ROOT / "SCOREBOARD.md"
REVIEWS = ROOT / "literature"
FIGURES = HERE / "figures"
INPUTS = ["chess/HexQueens/witnesses.txt", "chess/lean/Tours/count-values.txt",
          "chess/lean/HexQueens/NearFull.lean", "chess/lean/Uncrossed/Ten.lean",
          "chess/Uncrossed/classify.txt", "chess/lean/MonoQueens/Witnesses.lean"]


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
        scripts = sorted(HERE.glob("generate_*.py"))
        for script in scripts:
            shutil.copyfile(script, out / script.name)
        for script in scripts:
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
    pages = sorted(p for p in ROOT.rglob("*.md")
                   if not any(part.startswith(".") for part in p.relative_to(ROOT).parts))
    links = {page: check_links([page]) for page in pages}
    reviews = set(REVIEWS.glob("*.md")) - {REVIEWS / "README.md"}
    assert SCOREBOARD in links[INDEX], "Missing scoreboard in the illustrated index"
    for review in reviews:
        assert review in links[REVIEWS / "README.md"], f"Unlisted review: {review.name}"
        assert review in links[SCOREBOARD], f"Uncited review: {review.name}"
        assert SCOREBOARD in links[review], f"Missing scoreboard link: {review.name}"
    for article in articles:
        assert article in links[INDEX], f"Missing from the index: {article.name}"
        assert article in links[SCOREBOARD], f"Missing from the scoreboard: {article.name}"
        assert SCOREBOARD in links[article], f"Missing scoreboard link: {article.name}"
        notes = reviews & links[article]
        assert len(notes) == 1, f"Expected one subject review for {article.name}"
        if re.fullmatch(r"A\d{6}", article.stem):
            review = next(iter(notes))
            assert f"(https://oeis.org/{article.stem})" in review.read_text(encoding="utf-8"), (
                f"{review.name} needs an OEIS reference for {article.stem}"
            )
        text = article.read_text(encoding="utf-8")
        # GitHub leaves display math unrendered inside expandable sections.
        for detail in re.findall(r"<details.*?>(.*?)</details>", text, re.S):
            assert "```math" not in detail and "$$" not in detail, (
                f"Move display math outside <details> in {article.name}"
            )
        assert INDEX in links[article], f"Missing return link: {article.name}"
        assert re.search(r"!\[[^\]]+\]\(figures/[^)]+\.svg\)", text), article.name
    targets = set().union(*links.values())
    figures = sorted(FIGURES.glob("*.svg"))
    for figure in figures:
        assert figure in targets, f"Unused figure: {figure.name}"
        svg = ElementTree.parse(figure).getroot()
        assert svg.tag == "{http://www.w3.org/2000/svg}svg" and "viewBox" in svg.attrib, figure.name
    regenerate()
    print(f"Checked {len(articles)} articles, {len(reviews)} literature reviews, "
          f"{len(figures)} figures and local links in {len(pages)} Markdown files.")


if __name__ == "__main__":
    main()
