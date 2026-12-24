# Source from a fresh shell. Keep the selected cargo-proofs recorder on PATH.
export CREUSOT_DATA_HOME="${CREUSOT_DATA_HOME:-$HOME/.local/share/creusot-v0.14.0/data}"
export PATH="$CREUSOT_DATA_HOME/bin:$(dirname "$CREUSOT_DATA_HOME")/cargo/bin:/opt/homebrew/opt/rustup/bin:$PATH"
export RUSTUP_TOOLCHAIN=nightly-2026-08-03 RUSTUP_AUTO_INSTALL=0
export WHY3CONFIG="$CREUSOT_DATA_HOME/creusot_why3.conf"
export DUNE_DIR_LOCATIONS="why3find:lib:$CREUSOT_DATA_HOME/share/why3find"
