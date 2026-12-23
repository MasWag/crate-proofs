#!/usr/bin/env python3.11
"""Load proofs.toml and exercise the pinned recorder's source scanner offline."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from annotate import stage

with tempfile.TemporaryDirectory() as staging:
    generated = Path(staging) / "src"
    stage(generated)
    def sources(directory):
        return {p.name: p.read_bytes() for p in directory.iterdir()}
    if sources(generated) != sources(ROOT / "src"):
        raise ValueError("Recording sources differ from the locked views profile")

store = Path(os.environ.get("CREUSOT_PROOFS_RS_STORE", ROOT.parent / ".work/selected-tools"))
receipt = json.loads((store / "receipt.json").read_text())
actual = receipt["inputs"]["repositories"]["proofs-rs"]
lock = json.loads((ROOT.parent / "aeneas/profiles/default/toolchain.lock.json").read_text())
expected = lock["repositories"]["proofs-rs"]
if any(actual[k] != expected[k] for k in ("tree", "revision")):
    raise ValueError("Unexpected proofs-rs checkout")
cli = store.resolve() / "proofs-rs/cli"
probe = ROOT / ".work/discovery-probe"
(probe / "src").mkdir(parents=True, exist_ok=True)
shutil.copyfile(cli / "Cargo.lock", probe / "Cargo.lock")
(probe / "Cargo.toml").write_text((cli / "Cargo.toml").read_text() + "\n[workspace]\n")
prefix = (cli / "src/main.rs").read_text().split("fn run() -> Result<()> {", 1)[0]
prefix = re.sub(r"(?m)^mod (\w+);", lambda m:
    '#[path = ' + json.dumps(str(cli / "src" / (m[1] + ".rs"))) + ']\nmod ' + m[1] + ';', prefix)
entry = r'''
fn main() -> Result<()> {
    let args = ProjectArgs { manifest_path: Some(PathBuf::from(MANIFEST)), ..Default::default() };
    let mut project = config::Project::load(&args)?;
    let config = project.config()?;
    project.cfg.insert(config.tool.name.clone());
    let contracts = scan::discover_for_tool(&project, &config.tool)?;
    let rows = contracts.iter().map(|c| serde_json::json!({
        "api_paths": c.api_paths, "precondition": c.precondition, "file": c.file,
        "first": c.first_line, "last": c.last_line
    })).collect::<Vec<_>>();
    println!("{}", serde_json::to_string_pretty(&rows)?);
    Ok(())
}
'''.replace("MANIFEST", json.dumps(str(ROOT / "Cargo.toml")))
(probe / "src/main.rs").write_text("#![allow(dead_code)]\n" + prefix + entry)
run = Path(tempfile.mkdtemp(prefix="discovery-", dir=ROOT / ".work"))
with (run / "build.log").open("w") as err, (run / "result.json").open("w") as out:
    subprocess.run(["cargo", "run", "--locked", "--offline", "--manifest-path", str(probe / "Cargo.toml")],
                   cwd="/private/tmp", env=dict(os.environ, RUSTUP_TOOLCHAIN="1.94.1"),
                   stdout=out, stderr=err, check=True)
rows = json.loads((run / "result.json").read_text())
apis = {f"<[u16] as utf16_iter::Utf16CharsEx>::{name}" for name in ("chars", "char_indices")}
if len(rows) != 2 or {api for r in rows for api in r["api_paths"]} != apis:
    raise ValueError(rows)
if any(r["precondition"] != "true" for r in rows):
    raise ValueError(rows)
print(run)
