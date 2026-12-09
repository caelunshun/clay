#!/bin/bash

set -euo pipefail
cd "$(dirname "$0")"

ROOT_MANIFEST="../../Cargo.toml"

cargo build

# Clean the `target` to avoid stale diagnostics.
cargo clean --manifest-path="$ROOT_MANIFEST" -p clay-frontend2

# N.B. `cargo` inherits its toolchain from the current directly, which is necessary in order for it
# to provide sensible rpaths to our custom driver.
RUSTC="target/debug/err-fixer" cargo check --manifest-path="$ROOT_MANIFEST" -p clay-frontend2
