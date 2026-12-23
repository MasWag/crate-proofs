"""Check source identity outside the three reviewed modules and stream helper."""
from pathlib import Path
root = Path(__file__).resolve().parents[1]
src = root / ".work/source"
model = root / "verification/adaptation"
for name in ["README.md", "Cargo.toml", "src/lib.rs"]:
    suffix = {"Cargo.toml": b"\n[workspace]\n", "src/lib.rs": b"mod stream;\n"}.get(name,b"")
    if (model/name).read_bytes() != (src/name).read_bytes() + suffix:
        raise ValueError("unexpected changes to " + name)
if (root/"Cargo.lock").read_bytes() != (model/"Cargo.lock").read_bytes():
    raise ValueError("lockfiles disagree")
for name in ["enc.rs","dec.rs","stream.rs"]:
    if not (model/"src"/name).is_file():
        raise ValueError("missing "+name)
