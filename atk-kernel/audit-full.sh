#!/bin/bash
# Auditoria completa do atk-kernel no pino atual (uma rodada, Railway mcore-lean-audit).
# Compila ATK, ATKExtra, FINAL_ROOT e ATKClosureAudit com o cache da Mathlib do volume /data,
# compila um a um os módulos de ATK/ que nenhum alvo importa, roda #auditoria_atk sobre tudo e
# imprime o TSV, a auditoria dos órfãos e a nova proveniência (gzip+base64 em blocos) no log.
set -uo pipefail
cd /src/atk-kernel
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
mountpoint -q /data || { echo PERSISTENT_VOLUME_REQUIRED; exit 1; }
key=$(sha256sum lean-toolchain lake-manifest.json | sha256sum | cut -d' ' -f1)
root="/data/lean/$key"
mkdir -p "$root/lake" "$root/full"
exec 9>"$root/lock"
flock -n 9 || { echo CACHE_LOCKED; exit 1; }
if [ ! -L .lake ]; then
  if [ -d .lake ]; then cp -an .lake/. "$root/lake/"; mv .lake ".lake.image.$$"; fi
  ln -s "$root/lake" .lake
fi
echo "INICIO $(date -u +%FT%TZ) commit=${RAILWAY_GIT_COMMIT_SHA:-desconhecido}"
lean --version; lake --version
if [ ! -f "$root/cache-ready" ]; then lake exe cache get && touch "$root/cache-ready"; fi
( while sleep 120; do echo "HEARTBEAT $(date -u +%FT%TZ)"; done ) & hb=$!
trap 'kill $hb 2>/dev/null || true' EXIT
OUT="$root/full"
emit() {  # emit TAG FILE : gzip+base64 em blocos de 3000 caracteres
  local tag=$1 f=$2
  echo "===${tag}_SHA256 $(sha256sum "$f" | cut -d' ' -f1) bytes=$(wc -c < "$f")"
  gzip -9c "$f" | base64 -w0 | fold -w 3000 | awk -v t="$tag" '{printf "===%s_PARTE %05d %s\n", t, NR, $0}'
  echo "===${tag}_FIM"
}
t0=$(date +%s)
lake build ATK ATKExtra FINAL_ROOT ATKClosureAudit > "$OUT/build.log" 2>&1; rc=$?
echo "BUILD_ALVOS rc=$rc segundos=$(( $(date +%s) - t0 ))"
grep -E "^(error|✖)" "$OUT/build.log" | head -40
# órfãos: módulos de ATK/ fora do fecho dos alvos, em ordem topológica
python3 - > "$OUT/orfaos.txt" <<'PY'
import os, re
def mods():
    for dp, _, fs in os.walk("ATK"):
        for f in fs:
            if f.endswith(".lean"):
                p = os.path.join(dp, f); yield p[:-5].replace("/", "."), p
todos = dict(mods())
def imps(p):
    s = open(p, encoding="utf-8", errors="replace").read()
    return [t for l in re.findall(r"^\s*import\s+([^\n]+)", s, re.M) for t in l.split("--")[0].split()]
def path(m):
    for base in (".", "FINAL_ROOT"):
        q = os.path.join(base, m.replace(".", "/") + ".lean")
        if os.path.exists(q): return q
vistos = set(); pilha = ["ATK", "ATKExtra", "FINAL_ROOT", "ATKClosureAudit", "ATKExterno"]
while pilha:
    m = pilha.pop(); p = path(m)
    if not p or m in vistos: continue
    vistos.add(m); pilha.extend(imps(p))
orf = [m for m in todos if m not in vistos]
feito, ordem = set(), []
def visita(m):
    if m in feito: return
    feito.add(m)
    for d in imps(todos[m]):
        if d in todos and d in orf: visita(d)
    ordem.append(m)
for m in sorted(orf): visita(m)
print("\n".join(ordem))
PY
echo "ORFAOS $(wc -l < "$OUT/orfaos.txt")"
: > "$OUT/orfaos_ok.txt"; : > "$OUT/orfaos_status.tsv"
while read -r m; do
  [ -z "$m" ] && continue
  f="${m//.//}.lean"; o=".lake/build/lib/lean/${m//.//}"
  mkdir -p "$(dirname "$o")"
  if timeout 1800 lake env lean -o "$o.olean" -i "$o.ilean" "$f" > "$OUT/orf_$m.log" 2>&1 && ! grep -q "sorryAx\|: error" "$OUT/orf_$m.log"; then
    echo "$m" >> "$OUT/orfaos_ok.txt"; st=COMPILOU
  else st=FALHOU; fi
  printf '%s\t%s\t%s\n' "$m" "$st" "$(grep -m1 ': error' "$OUT/orf_$m.log" | cut -c1-300)" >> "$OUT/orfaos_status.tsv"
  echo "ORFAO $st $m"
done < "$OUT/orfaos.txt"
# auditoria de todos os teoremas ATK.* dos alvos
{ echo "import ATK"; echo "import ATKExtra"; echo "import ATKClosureAudit"; echo "import FINAL_ROOT"; echo "import Lean"
  sed -e 's/^import Lean\s*$//' audits/AuditoriaAxiomas.lean; echo; echo "#auditoria_atk"; } > "$OUT/driver.lean"
lake env lean "$OUT/driver.lean" > "$OUT/auditoria_axiomas.tsv" 2> "$OUT/driver.err"; echo "AUDITORIA_ALVOS rc=$? $(tail -1 "$OUT/auditoria_axiomas.tsv")"
head -c 3000 "$OUT/driver.err"
# auditoria por módulo dos órfãos que compilaram
: > "$OUT/auditoria_orfaos.tsv"
while read -r m; do
  [ -z "$m" ] && continue
  { echo "import $m"; echo "import Lean"; sed -e 's/^import Lean\s*$//' audits/AuditoriaModulo.lean; echo; echo "#auditoria_mod $m"; } > "$OUT/drv_orf.lean"
  lake env lean "$OUT/drv_orf.lean" >> "$OUT/auditoria_orfaos.tsv" 2>> "$OUT/driver.err"
done < "$OUT/orfaos_ok.txt"
grep -c "^TEOREMA" "$OUT/auditoria_orfaos.tsv" | sed 's/^/AUDITORIA_ORFAOS teoremas=/'
grep "PROIBIDO" "$OUT/auditoria_axiomas.tsv" "$OUT/auditoria_orfaos.tsv" | head -20
python3 scripts/congelar.py > "$OUT/congelar.out" 2>&1; cp audits/provenance.json "$OUT/provenance.json"; cat "$OUT/congelar.out"
emit TSV "$OUT/auditoria_axiomas.tsv"
emit ORFAOS_TSV "$OUT/auditoria_orfaos.tsv"
emit ORFAOS_STATUS "$OUT/orfaos_status.tsv"
emit PROVENANCE "$OUT/provenance.json"
grep -E "error|✖" "$OUT/build.log" | head -200 > "$OUT/build_erros.txt"; emit BUILD_ERROS "$OUT/build_erros.txt"
echo "FIM $(date -u +%FT%TZ) segundos=$(( $(date +%s) - t0 )) build_rc=$rc"
