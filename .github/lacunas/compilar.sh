#!/usr/bin/env bash
# Compila cada arquivo ainda nao verificado e informa o resultado real de cada um.
cd "$(dirname "$0")/../../atk-kernel"
lake exe cache get || { lake update && lake exe cache get; } || exit 2
lake build +ATK.FinalRoot || echo "::error::ATK.FinalRoot nao compilou"
mkdir -p ../logs-lacunas
falhas=0
for f in MCNF Indeterminados Lib DependenciaModelo TudoMathlib Grandezas; do
  if lake env lean "../.github/lacunas/$f.lean" > "../logs-lacunas/$f.log" 2>&1 && ! grep -q sorryAx "../logs-lacunas/$f.log"; then
    echo "$f OK"
  else
    echo "$f FAIL"; falhas=$((falhas+1))
    grep -m3 -A4 'error' "../logs-lacunas/$f.log" | tr '\n' ' ' | head -c 900 | sed "s/^/::error title=$f::/"; echo
  fi
  cat "../logs-lacunas/$f.log"
done
exit $falhas
