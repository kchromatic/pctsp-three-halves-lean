#!/usr/bin/env bash
# Build the proof and run the local examples, axiom checks and kernel replay.
# Optional arguments are global Lake options. See README for the separate
# Comparator step, which requires a fresh checkout and Linux sandboxing.
set -euo pipefail
cd "$(dirname "$0")"
lake "$@" build PCTSP:elabArts +Solution:olean +Challenge:olean
lake "$@" env lean Examples.lean
lake "$@" env lean Audit.lean
lake "$@" env lean --run Replay.lean
