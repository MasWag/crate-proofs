"""Instantiate only our own width-specific Lean proofs against both generated bodies."""
from pathlib import Path

for name in ("Bounds", "Merge", "Trace", "Union", "Output", "Minimum", "Split", "Optimal"):
    text = Path(f"{name}.lean").read_text()
    for old, new in (("IPv4", "IPv6"), ("Ipv4", "Ipv6"), ("ipv4", "ipv6"), ("32", "128"),
                     ("namespace Aggregate", "namespace Aggregate6"),
                     ("end Aggregate", "end Aggregate6")):
        text = text.replace(old, new)
    for dep in ("Bounds", "Merge", "Trace", "Union", "Output", "Split", "Minimum"):
        text = text.replace("import " + dep, "import " + dep + "6")
    text = text.replace("Aggregate.Net", "Aggregate6.Net").replace("Aggregate.Trace", "Aggregate6.Trace")
    Path(f"{name}6.lean").write_text(text)
