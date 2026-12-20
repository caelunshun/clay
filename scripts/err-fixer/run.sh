#!/bin/bash

set -euo pipefail
cd "$(dirname "$0")"

ROOT_MANIFEST="../../Cargo.toml"
PROJ_TARGET_DIR="target_proj"

# Rebuild rustc driver
cargo build

# Clean the `target` to avoid stale diagnostics.
CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo clean --manifest-path="$ROOT_MANIFEST" -p clay-frontend

# Reset existing code
git checkout -- ../../crates

# Run `cargo fix`
# N.B. `cargo` inherits its toolchain from the CWD, which is necessary in order for it to provide
# sensible rpaths to our custom driver.
CARGO_FIX_MAX_RETRIES=1 RUSTC="target/debug/err-fixer" CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo fix --broken-code --allow-dirty --manifest-path="$ROOT_MANIFEST" -p clay-frontend || true
CARGO_FIX_MAX_RETRIES=1 RUSTC="target/debug/err-fixer" CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo fix --broken-code --allow-dirty --manifest-path="$ROOT_MANIFEST" -p clay-frontend || true
CARGO_FIX_MAX_RETRIES=1 RUSTC="target/debug/err-fixer" CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo fix --broken-code --allow-dirty --manifest-path="$ROOT_MANIFEST" -p clay-frontend || true

# Run `rustfmt`
cargo fmt --manifest-path="$ROOT_MANIFEST" -p clay-frontend
