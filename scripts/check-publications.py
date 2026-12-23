"""Validate the offline report inventory, optionally comparing public proofs.rs metadata."""
import argparse
import json
import re
import subprocess
import tomllib
from collections import defaultdict
from pathlib import Path
from uuid import UUID

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "verification/publications.json"
SITE = "https://proofs.rs"
START = "<!-- publications:start -->"
END = "<!-- publications:end -->"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def public_fields(report):
    if (report["username"] != "MasWag" or report["visibility"] != "public"
            or report["withdrawn_at"] or report["revision_no"] != report["latest_revision_no"]):
        raise ValueError(f"Unexpected author or publication state for {report['id']}")
    run, = report["run_ids"]
    source = report["evidence_url"].removeprefix("https://github.com/MasWag/crate-proofs/tree/")
    return dict(id=report["id"], revision=report["revision_no"], date=report["created_at"][:10],
                target=f"{report['crate']}/{report['version']}", tool=report["tool_id"],
                tool_version=report["tool_version"], claims=report["claim_count"],
                findings=report["finding_count"], source=source, run=run)


def fetch(path):
    return subprocess.check_output(["curl", "-fsS", "--max-time", "40", "--retry", "2",
                                    SITE + path], text=True)


def compare_online(rows):
    ids = set()
    path = "/reports"
    visited = set()
    while path:
        if path in visited:
            raise ValueError("Repeated catalogue page")
        visited.add(path)
        page = fetch(path)
        for article in re.findall(r"<article\b.*?</article>", page, re.S):
            if ">MasWag</a>" in article:
                ids.add(int(re.search(r'href="/report/(\d+)"', article)[1]))
        link = re.search(r'href="(/reports\?cursor=[\w=-]+)"', page)
        path = link[1] if link else None
    delta = ids.symmetric_difference(row["id"] for row in rows)
    if delta:
        raise ValueError(f"Catalogue membership changed. Review report IDs {sorted(delta)}")
    for row in rows:
        latest = public_fields(json.loads(fetch(f"/api/v1/reports/{row['id']}")))
        changed = [key for key in latest if row[key] != latest[key]]
        if changed:
            raise ValueError(f"Review report {row['id']} before updating {changed}")


def validate(rows):
    if not rows:
        raise ValueError("Empty report inventory")
    seen = set()
    for r in rows:
        i = r["id"]
        target = r["target"]
        sha = r["source"]
        if type(i) is not int or i <= 0 or i in seen:
            raise ValueError(f"Invalid or duplicate report {i}")
        seen.add(i)
        if not re.fullmatch(r"[\w-]+/\d[\w.+-]*", target) or not (ROOT / target).is_dir():
            raise ValueError(f"Missing or invalid target {target}")
        if not re.fullmatch("[a-f0-9]{40}", sha) or git("cat-file", "-t", f"{sha}:{target}") != "tree":
            raise ValueError(f"Missing source for report {i}")
        git("merge-base", "--is-ancestor", sha, "HEAD")
        # Keep the original package inputs available even after later supplements.
        files = git("ls-tree", "-r", "--name-only", sha, target).splitlines()
        required = {"source.lock.json", "theorems.json", "proofs.toml", "proofs-archive.toml",
                    "Cargo.lock", "summary.json", "archive.json"}
        missing = [f for f in files if Path(f).name in required and not (ROOT / f).is_file()]
        if missing:
            raise ValueError(f"Missing report {i} inputs: {missing}")
        UUID(r["run"])
        if (r["revision"] < 1 or r["claims"] < 1 or r["findings"] < 0
                or r["tool"] not in ("aeneas", "creusot", "kani")
                or not r["scope"] or not r["profile"] or not r["tool_version"]):
            raise ValueError(f"Incomplete metadata for report {i}")


def table(rows):
    groups = defaultdict(list)
    for row in rows:
        groups[row["target"]].append(row)

    def totals(key):
        return sum(r[key] for r in rows)

    versions = "version" if len(groups) == 1 else "versions"
    lines = [START, "", f"**{len(rows)} reports across {len(groups)} crate {versions}** with "
             f"{totals('claims')} recorded claims and {totals('findings')} findings.",
             "", "| Crate version | Reports by tool and revision | Claims | Findings |",
             "|---|---|---:|---:|"]
    for target, entries in sorted(groups.items()):
        links = ", ".join(f"[{r['tool']} #{r['id']} v{r['revision']}]({SITE}/report/{r['id']})"
                          for r in entries)
        lines.append(f"| [{target.replace('/', ' ')}]({target}/) | {links} | "
                     f"{sum(r['claims'] for r in entries)} | {sum(r['findings'] for r in entries)} |")
    return "\n".join(lines + ["", END])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--online", action="store_true", help="Check public catalogue and run identities")
    parser.add_argument("--write-readme", action="store_true", help="Render the reviewed local index")
    args = parser.parse_args()
    rows = json.loads(INDEX.read_text())["reports"]
    validate(rows)
    if args.online:
        compare_online(rows)
    for name in git("ls-files", "*proofs*.toml").splitlines():
        tomllib.loads((ROOT / name).read_text())
    for config in [ROOT / ".cargo/config", ROOT / ".cargo/config.toml"]:
        if config.exists():
            raise ValueError(f"Isolate repository-wide Cargo configuration before checking {config}")
    readme = ROOT / "README.md"
    text = readme.read_text()
    if text.count(START) != 1 or text.count(END) != 1:
        raise ValueError("Expected one README inventory")
    updated = text[:text.index(START)] + table(rows) + text[text.index(END) + len(END):]
    if updated != text:
        if not args.write_readme:
            raise ValueError("Stale inventory. Run scripts/check-publications.py --write-readme")
        readme.write_text(updated)
    print(f"Checked {len(rows)} reports and their source history. No proof replay performed.")


if __name__ == "__main__":
    main()
