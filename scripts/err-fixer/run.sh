#!/bin/bash

set -euo pipefail
cd "$(dirname "$0")"

function wait() {
    printf '%s' "$1"
    IFS= read -r <"/dev/tty"
}

ROOT_MANIFEST="../../Cargo.toml"
PROJ_TARGET_DIR="target_proj"

cargo build

# Clean the `target` to avoid stale diagnostics.
CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo clean --manifest-path="$ROOT_MANIFEST" -p clay-frontend

wait "About to reset..."

git checkout -- ../../crates

wait "About to run first pass..."

# N.B. `cargo` inherits its toolchain from the CWD, which is necessary in order for it to provide
# sensible rpaths to our custom driver.
CARGO_FIX_MAX_RETRIES=0 OMIT_EXCLUDED_DIAGNOSTICS=1 RUSTC="target/debug/err-fixer" CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo fix --manifest-path="$ROOT_MANIFEST" -p clay-frontend --allow-dirty --broken-code --profile test || true

wait "About to run second pass..."

CARGO_FIX_MAX_RETRIES=0 OMIT_EXCLUDED_DIAGNOSTICS=1 RUSTC="target/debug/err-fixer" CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo fix --manifest-path="$ROOT_MANIFEST" -p clay-frontend --allow-dirty --broken-code --profile test || true

wait "About to format..."

cargo fmt --manifest-path="$ROOT_MANIFEST" -p clay-frontend
