export PATH=/home/claude/lean/lean-4.34.1-linux/bin:$PATH
P=/home/claude/mlx/.lake/packages
LP=""
for d in mathlib batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible Cli; do LP="$LP:$P/$d/.lake/build/lib/lean"; done
export LEAN_PATH="${ATK_OUT:-/home/claude/atkbuild/out}${LP}"
