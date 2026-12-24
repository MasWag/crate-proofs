# Unicode XID character classification

This standalone package maps the two `UnicodeXID` methods to the
[scalar profile](../aeneas/profiles/scalar/specification.md) character
theorems. They use the original static tables and the methods extracted
from the unchanged release, with a character-to-scalar normalization of
Charon's intermediate representation. The binary search model covers
the observed success flag only. Both assumptions are recorded explicitly.
The adapted transcription supplies supporting Lean dependencies. Neither
mapped theorem takes the transcribed classifier as its subject.

Run `python3.12 check.py` for the release, Lean file and mapping checks.
For the separate Lean build, enter `proofs/` and run `lake build`.
For fresh extraction, follow the scalar profile's
[reproduction instructions](../aeneas/profiles/scalar/specification.md#reproduction).
See the [recorder configuration](../../../verification/aeneas-recorder.md)
for the separate standalone recording step.
