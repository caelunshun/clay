#!/bin/bash

set -euo pipefail
cd "$(dirname "$0")"

ROOT_MANIFEST="../../Cargo.toml"
PROJ_TARGET_DIR="target_proj"

cargo build

# Clean the `target` to avoid stale diagnostics.
CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo clean --manifest-path="$ROOT_MANIFEST" -p clay-frontend2

# N.B. `cargo` inherits its toolchain from the current directly, which is necessary in order for it
# to provide sensible rpaths to our custom driver.
git checkout -- ../../crates
RUSTC="target/debug/err-fixer" CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo fix --manifest-path="$ROOT_MANIFEST" -p clay-frontend2 --allow-dirty --broken-code || true

cargo fmt --manifest-path="$ROOT_MANIFEST" -p clay-frontend2
