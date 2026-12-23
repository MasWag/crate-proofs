# UTF-16 report scope

The report uses the views profile only. The files in `../src` are the
annotated inputs of that profile. The original files remain in the
locked release cache. The reporting profile is a separate local result.

The pinned cargo-proofs 0.4.1 scanner selects these methods with
precondition `true`.

| API | Source line in src/basic.rs | Body goal |
| --- | ---: | --- |
| `<[u16] as utf16_iter::Utf16CharsEx>::chars` | 76 | `vc_chars_slice_u16` |
| `<[u16] as utf16_iter::Utf16CharsEx>::char_indices` | 83 | `vc_char_indices_slice_u16` |

The scanner skips generic inherent impls and macro-generated APIs.
These two bodies each have a second goal for the constructor contract.
The recorder invocation checks the whole views selection so the
supporting constructors, projections and refinements are proved too.

From the creusot directory, after restoring the release and local tools,
run `python3.11 -B publication/check-discovery.py` to compare all recording
sources with regenerated views inputs and exercise the locked scanner and
configuration loader. The probe uses the checkout identified in
`../aeneas/profiles/default/toolchain.lock.json`. It creates no recorder state.
Use `bash publication/record.sh --local` in a clean workspace to exercise
the corresponding verifier invocation without Git access or upload.

On 2026-12-23 the local invocation proved all 44 expected Why3 roots in
23 modules in a fresh workspace. The two declaration spans matched the
source ranges above. Both their proof trees and Why3 sessions closed.
These checks do not constitute a recorded or published report.

For authorized recording, the pinned CLI requires a clean checkout at a
commit already on the GitHub remote. From the same creusot directory run
`bash publication/record.sh`. It selects the sibling tool store by default.
Set `UTF16_PROOFS_BIN` to its absolute cargo-proofs/bin directory when
using an external checkout. Inspect the resulting SARIF contracts and
commit before any publication. The script does not publish.
