"""Validate theorem anchors against immutable Git blobs and render the public index."""
import argparse
import json
from functools import lru_cache
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"
SOURCE = "https://github.com/qc-outreach/EquaCert/blob/"
SITE = "https://qc-outreach.github.io/rewrite-zoo/#families/results/"


def require(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(maxsize=None)
def pinned(revision, path):
    return subprocess.check_output(["git", "show", revision + ":" + path], cwd=ROOT)


def verify_link(ref, language):
    parts = re.fullmatch(re.escape(SOURCE) + r"([0-9a-f]{40})/([^#]+)#L([1-9][0-9]*)", ref["url"])
    require(parts, "Expected a pinned GitHub declaration link")
    revision, path, number = parts.groups()
    folder, suffix = {"agda": ("Agda/", ".agda"), "lean": ("Lean/", ".lean")}[language]
    require(path.startswith(folder) and path.endswith(suffix) and ".." not in path, path)
    source = pinned(revision, path)
    require(source == (ROOT / path).read_bytes(), "Update changed proof link for " + path)
    lines = source.decode("utf-8").splitlines()
    name = ref["name"].split(".")[-1]
    expected = name + " :" if language == "agda" else "theorem " + name + " "
    require(int(number) <= len(lines) and lines[int(number)-1].lstrip().startswith(expected),
            "Wrong theorem anchor for " + ref["name"] + " in " + path)
    return path


def validate(snapshot, claims):
    families = {f["id"]: f for f in snapshot["families"]}
    require(len(families) == len(snapshot["families"]), "Duplicate family")
    require(re.fullmatch(r"[a-f0-9]{40}", snapshot["revision"]), "Missing Zoo revision")
    modules = {p.stem for p in (ROOT / "Agda/Typed").glob("*.agda")} - {"All"}
    imports = re.findall(r"^import Typed\.(\w+)$", (ROOT / "Agda/Typed/All.agda").read_text(),
                         flags=re.MULTILINE)
    require(sorted(modules) == sorted(imports), "Typed.All must import every extension module exactly once")
    seen = set()
    for c in claims:
        family, result, kind = c["family"], c["result"], c["kind"]
        require(family in families and c["scope"].strip(), c["title"])
        key = (family, result, kind, c["title"])
        require(key not in seen, "Duplicate claim " + c["title"])
        seen.add(key)
        if kind in {"matrix-presentation", "pilot"}:
            require(result is None, "A matrix theorem or pilot cannot certify a Zoo presentation")
        else:
            require(kind in {"circuit-presentation", "group-order", "soundness", "completeness", "minimality"}
                    and result in families[family]["items"], "Wrong family/result pair " + str(key))
        path = verify_link(c["agda"], "agda")
        if kind == "pilot":
            require(path.startswith("Agda/Typed/") and Path(path).stem in modules, path)
        if "lean" in c:
            verify_link(c["lean"], "lean")
    return families


def render(snapshot, claims):
    families = validate(snapshot, claims)
    groups = [("Circuit results", lambda c: c["result"] is not None),
              ("Matrix presentations", lambda c: c["kind"] == "matrix-presentation"),
              ("Related examples", lambda c: c["kind"] == "pilot")]
    pairs = {(c["family"], c["result"]) for c in claims if c["result"] is not None}
    total = sum(len(f["items"]) for f in families.values())
    lines = ["# Rewrite Zoo proof index", "",
             f"The [catalogue snapshot](https://github.com/qc-outreach/rewrite-zoo/blob/{snapshot['revision']}/family-results.js) "
             f"lists {len(families)} families. This index links {len(pairs)} of {total} family and result pairs "
             "to one or more EquaCert claims. A link applies only to the stated scope. "
             "Some results occur under several families.", "",
             "The [machine-readable claims](zoo-proofs.json) use the pair of family and result IDs. "
             "Matrix presentations and related examples have no result ID. Keep them separate from "
             "proofs of a catalogue presentation. [Normal forms](zoo-families.json) use a separate set of IDs.", "",
             "Each link opens the declaration at a fixed commit. The typed workflow checks all new Agda "
             "modules, builds and audits the [Lean proof of Delorme 3.33](DELORME.md), and verifies the locations of earlier declarations. "
             "The original Agda suite runs when its sources change or on a manual dispatch. "
             "See [reproduction commands](PROOFS.md) for individual Agda and Lean checks.", ""]
    for title, include in groups:
        lines.extend(["## " + title, "", "| Family | Claim | Scope | Proof |", "| --- | --- | --- | --- |"])
        for c in filter(include, claims):
            family = families[c["family"]]
            links = " · ".join(f"[{lang.title()}]({c[lang]['url']})" for lang in ("agda", "lean") if lang in c)
            lines.append(f"| [{family['name']}]({SITE}{family['id']}) | {c['title']} | {c['scope']} | {links} |")
        lines.append("")
    lines.extend(["## How to add a theorem", "",
                  "1. Add the proof and import new typed modules in `Typed.All`. Run `./check typed`.",
                  "2. Commit the proof first. Add its immutable declaration URL, scope and catalogue IDs "
                  "to `docs/zoo-proofs.json`. Use a null result ID for a related example.",
                  "3. Run `python3 scripts/zoo_index.py --write` with full Git history and review the diff. "
                  "The validator checks the source location. A reviewer must still compare the theorem and assumptions with the catalogue.",
                  "4. Keep referenced commits in the Git history when merging. If a proof is rebased or squashed, refresh the links to the reachable revision before deleting its original branch.", ""])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    snapshot = json.loads((DOCS / "zoo-families.json").read_text(encoding="utf-8"))
    claims = json.loads((DOCS / "zoo-proofs.json").read_text(encoding="utf-8"))
    report = render(snapshot, claims)
    path = DOCS / "ZOO.md"
    if args.write:
        path.write_text(report, encoding="utf-8")
    require(report == path.read_text(encoding="utf-8"), "Regenerate docs/ZOO.md with --write")
    print(f"Verified {len(claims)} scoped entries and their declaration links.")


if __name__ == "__main__":
    main()
