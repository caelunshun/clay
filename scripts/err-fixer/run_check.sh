#!/bin/bash

set -euo pipefail
cd "$(dirname "$0")"

ROOT_MANIFEST="../../Cargo.toml"
PROJ_TARGET_DIR="target_proj"

# Rebuild rustc driver
cargo build

# Clean the `target` to avoid stale diagnostics.
CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo clean --manifest-path="$ROOT_MANIFEST" -p clay-frontend

# Run check
RUSTC="target/debug/err-fixer" CARGO_TARGET_DIR="$PROJ_TARGET_DIR" cargo check --manifest-path="$ROOT_MANIFEST" -p clay-frontend || true
