"""Fresh split-file extraction, proof build and transitive axiom check."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROFILE = ROOT / "aeneas/profiles/default"
WORK = ROOT / ".work"
TOOLS = WORK / "selected-tools"
BUILD = WORK / "build/default/aarch64-apple-darwin/proofs"
EXTRACT = ROOT.parents[1] / "scripts/aeneas-extract.py"
REPLAY = WORK / "runs"
REPLAY.mkdir(parents=True, exist_ok=True)
RUN = Path(tempfile.mkdtemp(prefix="stream-", dir=REPLAY))
print(RUN, flush=True)
PROOFS = RUN / "proofs"
INPUTS = [HERE / f for f in ("Stream.lean", "FunsExternal.lean", "verify.py", "verify.sh")]
INPUTS += [PROFILE / "proofs" / f for f in
           ("Proofs/String.lean", "Proofs/ShortEscape.lean", "Specs/Writer.lean",
            "Generated/aarch64-apple-darwin/WriterCore.lean")]
INPUTS += [PROFILE / "toolchain.lock.json", PROFILE / "extraction.json", EXTRACT,
           ROOT / "verification/adaptation/extraction.patch", ROOT / "source.lock.json",
           ROOT / "scripts/derive.py", ROOT / "scripts/environment.sh", TOOLS / "receipt.json"]
THEOREMS = ("length_bytes", "source_bytes", "new_key", "new_value", "suffix_bytes",
            "scan_cuts", "body_total", "full_body", "first_error", "unicode_source", "writer_contract")


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def snapshot():
    tools = json.loads((TOOLS / "receipt.json").read_text())
    require(tools["inputs"] == json.loads((PROFILE / "toolchain.lock.json").read_text()), "tool pins")
    for binary in ("charon", "charon-driver", "aeneas"):
        require(digest(Path(shutil.which(binary))) == tools["binaries"][binary], binary)
    return {str(p.relative_to(ROOT.parents[1])): digest(p) for p in INPUTS}


def run(args, log, cwd=ROOT):
    with (RUN / log).open("w") as f:
        subprocess.run(args, cwd=cwd, stdout=f, stderr=subprocess.STDOUT, check=True)


before = snapshot()
(RUN / "before.json").write_text(json.dumps(before, indent=2))
project = WORK / "extract"
def constructors(path):
    return re.findall(r"    pub fn new\(decoded: &'s str\) -> Self \{.*?\n    \}",
                      (path / "src/string.rs").read_text(), re.S)


bodies = constructors(project)
require(len(bodies) == 2 and bodies == constructors(WORK / "source"), "constructor drift")
os.environ["CARGO_TARGET_DIR"] = str(RUN / "target")
# Regenerate and compare the ordinary managed model first. Reuse its exact
# Charon command with two additional roots for the split-file sidecar.
baseline = RUN / "baseline"
run([sys.executable, EXTRACT, project, "--config", PROFILE / "extraction.json",
     "--output", baseline], "baseline.log")
require(digest(baseline / "WriterCore.lean") ==
        digest(PROFILE / "proofs/Generated/aarch64-apple-darwin/WriterCore.lean"), "baseline drift")
cmd = json.loads((baseline / "extraction.json").read_text())["commands"][0]
llbc = RUN / "WriterCore.llbc"
where = cmd.index("--dest-file")
cmd[where + 1] = str(llbc)
cmd[where:where] = ["--start-from", "crate::string::TomlKeyBuilder::new",
                    "--start-from", "crate::string::TomlStringBuilder::new"]
split = RUN / "split"
backend = ["aeneas", "-backend", "lean", "-split-files", "-dest", str(split), str(llbc)]
(RUN / "commands.json").write_text(json.dumps([cmd, backend], indent=2))
run(cmd, "charon.log", project)
run(backend, "aeneas.log", project)
require({p.name for p in split.iterdir()} ==
        {"Types.lean", "Funs.lean", "FunsExternal_Template.lean"}, "unexpected modules")
template = (split / "FunsExternal_Template.lean").read_text()
require(re.findall(r"^axiom .*", template, re.M) ==
        ["axiom core.str.Str.as_bytes : Str → Result (Slice Std.U8)"], "external drift")
for path in ("WriterCore", "Proofs", "Specs"):
    (PROOFS / path).mkdir(parents=True)
for file in ("Types.lean", "Funs.lean"):
    shutil.copyfile(split / file, PROOFS / "WriterCore" / file)
shutil.copyfile(HERE / "FunsExternal.lean", PROOFS / "WriterCore/FunsExternal.lean")
(PROOFS / "WriterCore.lean").write_text("import WriterCore.Funs\n")
shutil.copyfile(HERE / "Stream.lean", PROOFS / "Stream.lean")
for file in ("Proofs/String.lean", "Proofs/ShortEscape.lean", "Specs/Writer.lean"):
    shutil.copyfile(PROFILE / "proofs" / file, PROOFS / file)

os.environ["ELAN_TOOLCHAIN"] = (PROFILE / "proofs/lean-toolchain").read_text().strip()
paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=BUILD, text=True)
# Reuse only dependencies. Do not import the managed package's old oleans.
local = BUILD / ".lake/build/lib/lean"
os.environ["LEAN_PATH"] = os.pathsep.join([str(PROOFS)] +
    [p for p in paths.strip().split(os.pathsep) if Path(p).resolve() != local.resolve()])
models = {}
for module in ("WriterCore/Types", "WriterCore/FunsExternal", "WriterCore/Funs", "WriterCore",
               "Specs/Writer", "Proofs/String", "Proofs/ShortEscape", "Stream"):
    file = PROOFS / (module + ".lean")
    require(not re.search(r"\b(sorry|admit|axiom|opaque|native_decide)\b", file.read_text()), module)
    models[module] = digest(file)
    run(["lean", "-o", module + ".olean", module + ".lean"], module.replace("/", "-") + ".log", PROOFS)

names = ["WriterStream." + t for t in THEOREMS]
(PROOFS / "Audit.lean").write_text("import Stream\n" + "".join(f"#print axioms {n}\n" for n in names))
run(["lean", "Audit.lean"], "audit.log", PROOFS)
audit = {}
for line in (RUN / "audit.log").read_text().splitlines():
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
    require(match, line)
    name, deps = match.groups()
    audit[name] = deps.split(", ")
    require(set(audit[name]) <= {"propext", "Classical.choice", "Quot.sound"}, name)
require(list(audit) == names, "audit coverage")
run([sys.executable, "-B", "scripts/derive.py", "--check"], "derivation.log")
require(before == snapshot(), "changed inputs")
require(all(digest(PROOFS / (m + ".lean")) == d for m,d in models.items()), "changed proof files")
(RUN / "result.json").write_text(json.dumps(dict(inputs=before, models=models, audit=audit,
    llbc=digest(llbc), run=RUN.name), indent=2) + "\n")
print(f"Stream audit passed for {len(audit)} theorems")
