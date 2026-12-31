#!/usr/bin/env python3
"""SGD · motor de gênese de filtros diofantinos (ciclo K_{n+1} = K_n ∪ C(G(K_n, P_n))).

Obrigação P: restrições sobre soluções de a^x + b^y = c^z (expoentes ≥ 3), o terreno de Beal.
  G  (gerador):     candidatos "p ∣ a·b·c" para (p, m = p^k, x, y, z).
  R  (refutador):   busca exaustiva de resíduos a, b, c mod m, todos não divisíveis por p, com
                    a^x + b^y ≡ c^z (mod m). Achou → refutação registrada com o contraexemplo local.
  D  (demonstrador): sobreviventes viram teoremas Lean via `filtro_correto` + `decide +kernel`.
  C  (certificador): `lean` compila, `leanchecker --fresh` reverifica, `#print axioms` só pode ter
                    axiomas padrão (sem `sorryAx`, sem `Lean.ofReduceBool`).
  I  (integração):  certificados entram no conhecimento; a propagação gera, por assinatura, o
                    teorema conjunto (todos os primos certificados dividem a·b·c).
Uso: python3 -I motor.py <dir_saida> [pmax] [emax]
"""
import itertools, json, os, re, subprocess, sys, hashlib, time

OUT = os.path.abspath(sys.argv[1]); PMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 43; EMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 7
LEAN = os.environ.get('LEAN', 'lean'); CHECK = os.environ.get('LEANCHECKER', 'leanchecker')
NS = os.environ.get('SGD_NS', 'ATK.SGD')
os.makedirs(OUT, exist_ok=True)

def primos(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p ** .5) + 1))]

def gerar():
    cands = []
    for p in primos(PMAX):
        for k in (1, 2):
            m = p ** k
            if m > 64: continue
            for x, y, z in itertools.product(range(3, EMAX + 1), repeat=3):
                if x <= y:
                    cands.append((p, m, x, y, z))
    return cands

def refutar(p, m, x, y, z):
    px = {}; 
    for a in range(m):
        if a % p: px.setdefault(pow(a, x, m), a)
    py = {}
    for b in range(m):
        if b % p: py.setdefault(pow(b, y, m), b)
    pz = {}
    for c in range(m):
        if c % p: pz.setdefault(pow(c, z, m), c)
    for ra, a in px.items():
        for rb, b in py.items():
            r = (ra + rb) % m
            if r in pz: return (a, b, pz[r])
    return None

def nome(p, m, x, y, z): return f"filtro_p{p}_m{m}_{x}_{y}_{z}"

NUCLEO = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'Nucleo.lean.tpl')).read()
NUCLEO = NUCLEO.split('-- teste:')[0].replace('namespace SGD', f'namespace {NS}')

def emitir(sobrev, assin):
    linhas = [f"/-! Gerado por motor.py em {time.strftime('%Y-%m-%dT%H:%MZ', time.gmtime())}. Não editar à mão. -/", NUCLEO.rstrip()]
    for (p, m, x, y, z) in sobrev:
        linhas.append(f"""
/-- Toda solução de a^{x} + b^{y} = c^{z} tem {p} ∣ a·b·c (verificado sobre os resíduos mod {m}). -/
theorem {nome(p, m, x, y, z)} (a b c : Nat) (h : a ^ {x} + b ^ {y} = c ^ {z}) : {p} ∣ a ∨ {p} ∣ b ∨ {p} ∣ c :=
  filtro_correto (m := {m}) (by decide) (by decide) (by decide +kernel) a b c h""")
    for (x, y, z), ps in sorted(assin.items()):
        if len(ps) < 2: continue
        conj = ' ∧ '.join(f"({p} ∣ a ∨ {p} ∣ b ∨ {p} ∣ c)" for (p, m) in ps)
        prova = ', '.join(f"{nome(p, m, x, y, z)} a b c h" for (p, m) in ps)
        linhas.append(f"""
/-- Propagação: todos os primos certificados para a assinatura ({x},{y},{z}). -/
theorem assinatura_{x}_{y}_{z} (a b c : Nat) (h : a ^ {x} + b ^ {y} = c ^ {z}) :
    {conj} :=
  ⟨{prova}⟩""")
    linhas.append(f"\nend {NS}\n")
    for (p, m, x, y, z) in sobrev: linhas.append(f"#print axioms {NS}.{nome(p, m, x, y, z)}")
    for (x, y, z), ps in sorted(assin.items()):
        if len(ps) >= 2: linhas.append(f"#print axioms {NS}.assinatura_{x}_{y}_{z}")
    return '\n'.join(linhas) + '\n'

def certificar(arq, modulo):
    t = time.time()
    r = subprocess.run([LEAN, '-o', os.path.join(OUT, modulo + '.olean'), arq], capture_output=True, text=True, cwd=OUT)
    saida = r.stdout + r.stderr
    erros = [l for l in saida.splitlines() if 'error' in l]
    ax = {}
    for mt in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", saida):
        ax[mt.group(1)] = [s.strip() for s in (mt.group(2) or '').replace('\n', ' ').split(',') if s.strip()]
    env = dict(os.environ, LEAN_PATH=OUT + ':' + os.environ.get('LEAN_LIB', ''))
    lc = subprocess.run([CHECK, '--fresh', modulo], capture_output=True, text=True, cwd=OUT, env=env)
    return {'compilou': r.returncode == 0 and not erros, 'erros': erros[:20], 'axiomas': ax,
            'leanchecker_fresh': lc.returncode == 0, 'leanchecker_saida': (lc.stdout + lc.stderr)[-500:], 'segundos': round(time.time() - t, 1)}

def main():
    K = {'certificados': [], 'refutacoes': [], 'sem_decisao': []}
    cands = gerar()
    sobrev = []
    for c in cands:
        ce = refutar(*c)
        if ce: K['refutacoes'].append({'candidato': c, 'contraexemplo_mod_m': ce})
        else: sobrev.append(c)
    # minimiza: para (p, x, y, z) basta o menor m que funciona
    melhor = {}
    for (p, m, x, y, z) in sobrev:
        k = (p, x, y, z)
        if k not in melhor or m < melhor[k][1]: melhor[k] = (p, m, x, y, z)
    sobrev = sorted(melhor.values(), key=lambda t: (t[2], t[3], t[4], t[0]))
    assin = {}
    for (p, m, x, y, z) in sobrev: assin.setdefault((x, y, z), []).append((p, m))
    modulo = 'FiltrosBeal'
    arq = os.path.join(OUT, modulo + '.lean')
    open(arq, 'w').write(emitir(sobrev, assin))
    cert = certificar(arq, modulo)
    padrao = {'propext', 'Classical.choice', 'Quot.sound'}
    ok_ax = all(set(v) <= padrao for v in cert['axiomas'].values()) and len(cert['axiomas']) > 0
    valido = cert['compilou'] and cert['leanchecker_fresh'] and ok_ax
    sha = hashlib.sha256(open(arq, 'rb').read()).hexdigest()
    for (p, m, x, y, z) in sobrev:
        n = f"{NS}.{nome(p, m, x, y, z)}"
        item = {'teorema': n, 'enunciado': f"∀ a b c : ℕ, a^{x} + b^{y} = c^{z} → {p} ∣ a ∨ {p} ∣ b ∨ {p} ∣ c", 'modulo_resíduos': m,
                'axiomas': cert['axiomas'].get(n), 'estatuto': 'universal' if valido else 'candidato_nao_certificado'}
        (K['certificados'] if valido else K['sem_decisao']).append(item)
    K['propagacao'] = {f"{x},{y},{z}": [p for (p, m) in ps] for (x, y, z), ps in sorted(assin.items())}
    K['certificacao'] = dict(cert, arquivo=os.path.basename(arq), sha256=sha, axiomas_so_padrao=ok_ax, valido=valido)
    K['resumo'] = {'candidatos': len(cands), 'refutados': len(K['refutacoes']), 'sobreviventes_minimizados': len(sobrev),
                   'certificados': len(K['certificados']), 'assinaturas_com_algum_primo': len(assin),
                   'assinaturas_sem_filtro': sorted({(x, y, z) for (_, _, x, y, z) in cands} - set(assin))}
    json.dump(K, open(os.path.join(OUT, 'conhecimento.json'), 'w'), ensure_ascii=False, indent=1, default=list)
    print(json.dumps({'resumo': K['resumo'], 'certificacao': {k: v for k, v in K['certificacao'].items() if k != 'axiomas'}}, ensure_ascii=False, indent=1, default=list))

if __name__ == '__main__':
    main()
