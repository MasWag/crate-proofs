"""Instantiate the frozen clauses with the generated release entry points."""
from pathlib import Path
import os

spec = (Path(os.environ["P"]) / "proofs/Specs.lean").read_text()


def part(start, end):
    i = spec.index(start)
    return spec[i:spec.index(end, i)]


claims = part("/-- `state_change` returns", "/-! ### Accumulators")
for old, new in [
    ("state.state_change_adapted", "state.state_change"),
    ("state.definitions.state_try_from_adapted", "state.definitions.State.Insts.CoreConvertTryFromU8U8.try_from"),
    ("state.definitions.action_try_from_adapted", "state.definitions.Action.Insts.CoreConvertTryFromU8U8.try_from"),
    ("params.Params.iter_adapted", "params.Params.iter"),
    ("params_into_iter_adapted", "SharedAParams.Insts.CoreIterTraitsCollectIntoIteratorSharedASliceU16ParamsIter.into_iter"),
]:
    assert claims.count(old) == 1
    claims = claims.replace(old, new)

Path("Frozen.lean").write_text(
    "import Release.Funs\n"
    + part("open Aeneas", "/-- The verification-only `ByteCharAdapted`")
    + part("/-- `res` is the result", "/-- Apply the generated")
    + claims
    + "end AnstyleParseAdaptedSpec\n"
)
