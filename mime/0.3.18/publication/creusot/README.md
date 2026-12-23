# mime 0.3.18 Creusot recording package (prepared, not recorded)

`crate/` holds the Creusot verification copy (`src/`, `Cargo.*`, `why3find.json`, the
native comparison) and `proofs.toml` with report prose. `archive-mappings.json` maps the eight
claimed public methods to their Creusot modules. Recording follows the repository's
clap_lex 1.1.2 Creusot flow: the official CLI has no Creusot importer, so that flow uses a
patched recorder and an archive-import script. Neither has been prepared or exercised for
this crate. The CLI has not checked this package. The proof itself is produced by
`../../creusot/scripts/verify.py` (run `run-yq966cjw`).
