# Local evidence inventory, 2026-12-25

The [SHA-256 manifest](local-evidence.sha256) identifies 1,393 untracked files
across 33 crate versions in the working copy at `1b844d52`. It covers
20,828,688 bytes and 1,044 distinct file contents. Git does not preserve
untracked files. A fresh checkout cannot reconstruct this snapshot from the
manifest. The [publication inventory](publications.json) remains authoritative
for submitted reports.

The selection used `git ls-files --others --exclude-standard` before writing
these two files. It excludes ongoing work under `bit-vec/0.10.2/creusot/`,
`crc/` and `ipnet/`. It also excludes ignored files, including run caches.
From the root of the original working copy, check the recorded files with

```sh
shasum -a 256 -c verification/local-evidence.sha256
```

This reads files without running their contents. It detects missing or
changed files, including later edits made deliberately. It does not detect
additions, check execute permissions or replay any proofs.

## Disposition

| Group | Files | Interpretation |
|---|---:|---|
| cesu8 | 1,125 | 1,001 files under `creusot/evidence`, 123 publication artifacts and one report draft. The local snapshot of report 43 reflects revision 1. The inventory records revision 2. |
| clock-dbm | 39 | 35 historical evidence and publication files plus four files from the unpacked release, including two CI workflows. Preserve the release layout and review raw logs separately. |
| Finding records and issue drafts | 100 | Ten versions have files under `verification/findings`. Inclusion here makes no claim about reproduction, novelty or upstream submission. |
| Additional investigation material | 6 | bit-vec inventory, mime registry metadata, sha1_smol extraction notes and a three-file unicode-xid native harness. |
| Publication records | 30 | Earlier receipts, report snapshots and editorial files, including strsim fixtures. The local unicode-ident snapshot of report 45 reflects revision 1. The inventory records revision 2. |
| unicode-xid alternative profiles | 52 | The old 31-file publication package uses the numeric transcription. The 21-file Creusot draft changes static tables to constants and has a placeholder run ID. Report 98 uses `scalar-publication` instead. |
| unicode-properties and untrusted | 32 | Aeneas probes blocked on character operations or generated Lean and callbacks. Reports 93 and 70 use separate Creusot proofs. |
| glob | 7 | A draft inventory and an unsuccessful Creusot feasibility probe. |
| Miscellaneous setup | 2 | A data-encoding ignore file and a lexical-parse-integer preparation config. Their bytes also occur in other packages. |

## Duplicates and privacy

Comparing raw Git blob IDs with `git ls-tree -r 1b844d52` found 115 paths
whose contents already exist in that tree. Another 61 paths, all under cesu8,
match earlier blobs reachable through `git rev-list --objects 1b844d52`.
The remaining 1,217 paths contain 987 distinct payloads. Identical bytes
at different paths can be required by independent workspaces or evidence
checks. No duplicate was removed.

A limited scan found local user or temporary directory paths in 318 files,
mostly cesu8 and clock-dbm evidence. It found no obvious private-key headers
or common credential patterns. That scan cannot certify files for release.
Review logs, archives, manifests and service responses before sharing them.
The inventory contains only relative paths and digests.
