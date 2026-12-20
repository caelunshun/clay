#!/bin/bash

set -euo pipefail
cd "$(dirname "$0")"

function wait() {
    printf '%s' "$1"
    IFS= read -r <"/dev/tty"
}

ROOT_MANIFEST="../../Cargo.toml"
PROJ_TARGET_DIR="target_proj"

# Rebuild rustc driver
cargo build

# Clean the `target` to avoid stale diagnostics.
CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo clean --manifest-path="$ROOT_MANIFEST" -p clay-frontend

# Reset existing code
wait "About to reset..."
git checkout -- ../../crates

# Print original diagnostics
# N.B. `cargo` inherits its toolchain from the CWD, which is necessary in order for it to provide
# sensible rpaths to our custom driver.
wait "About to print first pass diagnostics..."
RUSTC="target/debug/err-fixer" CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo check --manifest-path="$ROOT_MANIFEST" -p clay-frontend || true

# Run first pass to remove bad imports.
# N.B. `cargo` inherits its toolchain from the CWD, which is necessary in order for it to provide
# sensible rpaths to our custom driver.
wait "About to print first pass diagnostics..."
RUSTC="target/debug/err-fixer" CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo check --manifest-path="$ROOT_MANIFEST" -p clay-frontend || true

wait "About to run first pass..."
CARGO_FIX_MAX_RETRIES=1 RUSTC="target/debug/err-fixer" CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo fix --broken-code --allow-dirty --manifest-path="$ROOT_MANIFEST" -p clay-frontend || true

# Run second pass to reintroduce item imports.
# N.B. `cargo` inherits its toolchain from the CWD, which is necessary in order for it to provide
# sensible rpaths to our custom driver.
wait "About to print second pass diagnostics..."
RUSTC="target/debug/err-fixer" CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo check --manifest-path="$ROOT_MANIFEST" -p clay-frontend || true

wait "About to run second pass..."
CARGO_FIX_MAX_RETRIES=1 RUSTC="target/debug/err-fixer" CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo fix --broken-code --allow-dirty --manifest-path="$ROOT_MANIFEST" -p clay-frontend || true

# Run third pass to reintroduce trait imports.
# N.B. `cargo` inherits its toolchain from the CWD, which is necessary in order for it to provide
# sensible rpaths to our custom driver.
wait "About to print third pass diagnostics..."
RUSTC="target/debug/err-fixer" CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo check --manifest-path="$ROOT_MANIFEST" -p clay-frontend || true

wait "About to run third pass..."
CARGO_FIX_MAX_RETRIES=1 RUSTC="target/debug/err-fixer" CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo fix --broken-code --allow-dirty --manifest-path="$ROOT_MANIFEST" -p clay-frontend || true

# Run rustfmt
wait "About to run rustfmt..."
cargo fmt --manifest-path="$ROOT_MANIFEST" -p clay-frontend
