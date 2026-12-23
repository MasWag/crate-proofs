# Creusot 0.14.0 environment for this workspace. Do not combine with an Aeneas environment.
# The Homebrew rustup proxies must precede ~/.cargo/bin; otherwise creusot-rustc cannot load
# librustc_driver from the pinned nightly.
export CREUSOT_DATA_HOME="${CREUSOT_DATA_HOME:-$HOME/.local/share/creusot-v0.14.0/data}"
export RUSTUP_TOOLCHAIN=nightly-2026-08-03 CARGO_NET_OFFLINE=true RUSTUP_AUTO_INSTALL=0 TMPDIR=/private/tmp
export PATH="$CREUSOT_DATA_HOME/bin:$CREUSOT_DATA_HOME/../cargo/bin:/opt/homebrew/opt/rustup/bin:${CARGO_HOME:-$HOME/.cargo}/bin:$PATH"
export WHY3CONFIG="$CREUSOT_DATA_HOME/creusot_why3.conf" DUNE_DIR_LOCATIONS="why3find:lib:$CREUSOT_DATA_HOME/share/why3find"
