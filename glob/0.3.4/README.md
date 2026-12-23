# glob 0.3.4 (Aeneas + Lean)

Managed Aeneas workspace for the crates.io release `glob 0.3.4`
(archive SHA-256 `e4eba85ea1d0a966a983acd07deee566e67395d2d96b6fb39e62b5a833f1eb0b`,
upstream commit `cfa2a58f2e44373573f657ec25b3621e44714dee`).

| Path | Content |
| --- | --- |
| `source.lock.json` | Archive URL, checksum and full file inventory; restored to `.work/source`. |
| `Cargo.toml`, `Cargo.lock` | Independent workspace compiling the restored release (lockfile carries the repository's unused-patch entry). |
| `aeneas/profiles/default/` | Release-body extraction (`Glob.lean`) and proofs of `MatchOptions` constructors and derives. |
| `aeneas/profiles/adapted/` | Add-only rewrite of the pattern core (`patches/`, `adapted-source.json`), extraction (`GlobAdapted.lean`), independent specification, proofs, coverage ledger. |
| `scripts/` | `setup.sh`, `verify.sh` (managed runner wrappers), `check-extraction.py` (pinned Charon/Aeneas regeneration and byte comparison). |
| `verification/findings/` | GLOB-001..003 records, issue drafts and native reproducers. |
| `creusot/` | Round-2 Creusot feasibility probe (blocked; records, no claims). |
| `publication/` | proofs.rs report package (default profile only); `python3 publication/check.py`. Not recorded or published. |

Commands (from this directory, with Homebrew rustup first in `PATH` and `RUSTUP_AUTO_INSTALL=0`):

```bash
bash scripts/setup.sh --offline
bash scripts/setup.sh --profile adapted --offline
bash scripts/verify.sh --offline
bash scripts/verify.sh --profile adapted --offline
python3 publication/check.py
```

Results and scope: [default](aeneas/profiles/default/results.md),
[adapted](aeneas/profiles/adapted/results.md), coverage ledger
[api-inventory.md](aeneas/profiles/adapted/api-inventory.md).
