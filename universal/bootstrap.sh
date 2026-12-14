#!/usr/bin/env bash
set -euo pipefail
# Debian/Ubuntu; run as root or with sudo.
if [ "$(id -u)" = 0 ]; then SUDO=(); else SUDO=(sudo); fi
"${SUDO[@]}" apt-get update
"${SUDO[@]}" apt-get install -y git curl ca-certificates build-essential cmake ninja-build python3 python3-venv python3-pip latexmk texlive-latex-extra texlive-xetex texlive-fonts-recommended biber pandoc
if ! command -v elan >/dev/null && [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install leanprover/lean4:v4.19.0
elan default leanprover/lean4:v4.19.0
for version in v4.33.1 v4.34.1; do
  elan toolchain install "leanprover/lean4:$version" || printf 'TOOLCHAIN_UNAVAILABLE %s\n' "$version" >&2
done
python3 -m venv .venv
.venv/bin/python -m pip install sympy mpmath numpy scipy pytest
lean --version
lake --version
g++ --version
latexmk --version
