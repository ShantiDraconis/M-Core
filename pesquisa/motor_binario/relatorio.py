#!/usr/bin/env python3
"""Consolida os vereditos do kernel em registro/MOTOR_BINARIO_<data>.json e num resumo em Markdown."""
import json, sys, collections, hashlib, datetime

res = json.load(open(sys.argv[1]))
conj = json.load(open(sys.argv[2]))
bits = json.load(open(sys.argv[3]))
bits_cod = json.load(open(sys.argv[4]))
bloq = json.load(open(sys.argv[5]))
out_json, out_md = sys.argv[6], sys.argv[7]


def arm(cs, pref):
    xs = [c for c in cs if c["origem"].startswith(pref)] if pref != "base" else [c for c in cs if c["origem"] == "base"]
    return xs


tab = {}
for conjunto in ("calibracao", "alvo"):
    js = [j for j in res if j["conjunto"] == conjunto]
    row = {"arquivos": len(js)}
    for nome, pref in (("motor", "motor"), ("linha_de_base", "base")):
        cs = [c for j in js for c in arm(j["cands"], pref)]
        v = collections.Counter(c.get("veredito", "sem_resultado").split(":")[0] for c in cs)
        goals_ok = sum(any(c.get("veredito") == "aceito" for c in arm(j["cands"], pref)) for j in js)
        row[nome] = {"candidatos": len(cs), "aceitos": v.get("aceito", 0), "alvos_fechados": goals_ok,
                     "vereditos": dict(v)}
    # contribuição exclusiva
    only_m = sum(any(c.get("veredito") == "aceito" for c in arm(j["cands"], "motor")) and
                 not any(c.get("veredito") == "aceito" for c in arm(j["cands"], "base")) for j in js)
    only_b = sum(any(c.get("veredito") == "aceito" for c in arm(j["cands"], "base")) and
                 not any(c.get("veredito") == "aceito" for c in arm(j["cands"], "motor")) for j in js)
    row["so_motor"] = only_m
    row["so_linha_de_base"] = only_b
    tab[conjunto] = row

aceitos_alvo = [{"arquivo": j["id"], "bloqueio": j.get("bloqueio"), "lado": j.get("lado"), "tatica": c["tac"],
                 "origem": c["origem"], "axiomas": c.get("axiomas")}
                for j in res if j["conjunto"] == "alvo" for c in j["cands"] if c.get("veredito") == "aceito"]
aceitos_cal = [{"teorema": j["alvo"], "tatica": c["tac"], "origem": c["origem"]}
               for j in res if j["conjunto"] == "calibracao" for c in j["cands"] if c.get("veredito") == "aceito"]

AUTO = ('eq_', 'sizeOf', 'injEq', 'inj', 'noConfusion')
def _auto(n): return any(n.split('.')[-1].startswith(p) for p in AUTO)
cal_split = {}
for lab, f in (("geradas_automaticamente", lambda j: _auto(j["alvo"])), ("escritas_no_repo", lambda j: not _auto(j["alvo"]))):
    js = [j for j in res if j["conjunto"] == "calibracao" and f(j)]
    cal_split[lab] = {"teoremas": len(js),
        "motor": sum(any(c.get("veredito") == "aceito" for c in arm(j["cands"], "motor")) for j in js),
        "linha_de_base": sum(any(c.get("veredito") == "aceito" for c in arm(j["cands"], "base")) for j in js)}
tab["calibracao"]["por_origem_do_teorema"] = cal_split
CONHECIDOS = {"B1": "ATK.BaezDuarteBridge.baezDuarteCriterion", "B4": "ATK.CookLevinNP.cookLevin", "B9": "ATK.BLProva.bohrLandau"}
m_cal, b_cal = tab["calibracao"]["motor"]["alvos_fechados"], tab["calibracao"]["linha_de_base"]["alvos_fechados"]
m_alv, b_alv = tab["alvo"]["motor"]["alvos_fechados"], tab["alvo"]["linha_de_base"]["alvos_fechados"]
supera = (m_alv > b_alv) or (m_alv == b_alv and m_cal > b_cal)
estado = "CONVERGING" if supera else "REFUTED"

doc = {
    "schema": "mcore.registro.v1/motor-binario",
    "data": datetime.date.today().isoformat(),
    "pergunta": "a 'matemática computacional binária' (operadores R, D, I, E, G, X, S sobre bits) gera mais candidatos aceitos pelo kernel do que a busca comum, nos bloqueios do FINAL_ROOT?",
    "criterio_V": "kernel do Lean: elabora sem erro, #print axioms ⊆ {propext, Classical.choice, Quot.sound}, termo não usa o próprio alvo nem declaração de enunciado idêntico",
    "ambiente": {
        "lean": "leanprover/lean4:v4.34.1",
        "mathlib": "d13f23b723b8a846827a245b89c10fc7d3f11612 (release atk-tooling-mathlib-d13f23b do M-Core)",
        "pino_atual_atk_kernel": "lean 4.35.0 / mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679",
        "nota": "o cache da Mathlib do pino está bloqueado neste ambiente; usamos a Mathlib que o atk-kernel usou em out/2026. Qualquer aceito aqui fica VERIFICATION_REQUIRED até reconferir no pino.",
        "modulos_atk_compilados": 178, "modulos_atk_no_fecho": 202,
        "modulos_que_caem_na_mathlib_d13f23b": "24 (cadeia FltRegular: HasUniqueDiv), entre eles ATK.SubelosBeal e ATK.IntegracaoFCBSD",
        "gasto": "nenhum: só este ambiente; sem Railway, sem API",
    },
    "bloqueios": {
        "total_no_registro": bloq["total_bloqueios"], "restantes": bloq["restantes"],
        "com_lacuna_demonstrativa": 67,
        "sem_lacuna_demonstrativa": "690 (evidência desatualizada, workflows, módulos fora do build, PRs, 192 termos do atlas sem predicado no kernel): o motor não se aplica, não há o que 𝒱 julgar",
        "testados": len(conj["alvos"]), "testados_nota": "enunciados distintos que elaboram nesta Mathlib; cada um nos dois lados (prova de P e de ¬P)",
        "fora": conj["fora"],
    },
    "orcamento": {"candidatos_por_braco_por_arquivo": conj["K"], "maxHeartbeats_por_candidato": 100000},
    "corpus": bits["corpus"],
    "corpus_17104656_bits": "não encontrado: nenhum arquivo, registro ou commit do M-Core tem esse número ou um arquivo de 2.138.082 bytes",
    "dimensoes_em_bits": bits["dimensoes"],
    "teste_posicional": {"bruto": bits["teste_posicional"], "sem_comentarios": bits_cod["teste_posicional"]},
    "resultado": tab,
    "aceitos_no_alvo": aceitos_alvo,
    "leitura_dos_aceitos_no_alvo": {k: f"já provado no kernel por {v} (alvo ATK, auditoria_axiomas.tsv e EVIDENCE_REGISTRY); o bloqueio é de evidência/registro, não lacuna matemática; nada novo foi preenchido" for k, v in CONHECIDOS.items()},
    "lacunas_novas_preenchidas": 0,
    "refutacoes_aceitas": sum(1 for a in aceitos_alvo if a["lado"] == "refutacao"),
    "aceitos_na_calibracao": aceitos_cal,
    "estado_da_frente": {
        "estado": estado,
        "escopo": "uso como gerador de candidatos de prova/refutação para os bloqueios do FINAL_ROOT",
        "regra": "CONVERGING se o motor fecha mais alvos que a linha de base (ou empata no alvo e vence na calibração); REFUTED caso contrário",
    },
}
json.dump(doc, open(out_json, "w"), ensure_ascii=False, indent=1)

L = []
L.append(f"# Motor binário de preenchimento: teste nos bloqueios ({doc['data']})\n")
L.append(f"**Estado da frente (para esse uso): {estado}.**\n")
L.append(f"- Bloqueios testados: {len(conj['alvos'])} enunciados distintos (de 67 bloqueios com lacuna demonstrativa), nos lados P e ¬P.")
L.append(f"- Alvo: motor fechou {m_alv}, linha de base fechou {b_alv} (de {tab['alvo']['arquivos']} arquivos).")
L.append(f"- Calibração (teoremas já provados, prova escondida): motor {m_cal}, linha de base {b_cal} de {tab['calibracao']['arquivos']}; só o motor: {tab['calibracao']['so_motor']}, só a linha de base: {tab['calibracao']['so_linha_de_base']}.")
L.append(f"- Calibração só com teoremas escritos no repo: motor {cal_split['escritas_no_repo']['motor']}, linha de base {cal_split['escritas_no_repo']['linha_de_base']} de {cal_split['escritas_no_repo']['teoremas']}.")
L.append("- Os aceitos do alvo (B1, B4, B9) já eram teoremas do kernel com outro nome; lacunas novas preenchidas: 0.")
L.append(f"- Candidatos aceitos pelo kernel: motor {tab['alvo']['motor']['aceitos']}+{tab['calibracao']['motor']['aceitos']} (alvo+calibração), linha de base {tab['alvo']['linha_de_base']['aceitos']}+{tab['calibracao']['linha_de_base']['aceitos']}.")
L.append("")
L.append("## Corpus em bits\n")
L.append(f"- {bits['corpus']['bits']:,} bits ({bits['corpus']['bytes']:,} bytes) das fontes dos {bits['corpus']['modulos']} módulos; sha256 `{bits['corpus']['sha256']}`.".replace(",", "."))
L.append("- O corpus de 17.104.656 bits citado na proposta não está registrado no repositório.")
L.append(f"- Espectro: períodos dominantes {bits['dimensoes']['espectral']['periodos_dominantes_em_bits_no_primeiro_Mbit']} bits, a estrutura do byte UTF-8.")
tp = bits_cod["teste_posicional"]
L.append(f"- Teste posicional (sem comentários, mesmo comprimento, abertos contra outras definições): AUC {tp['vs_outras_defs_mesmo_comprimento']}. Perto de 0,5 quer dizer que um enunciado aberto não deixa marca própria nos bits.")
L.append("")
L.append("## Vereditos por braço\n")
for c in ("alvo", "calibracao"):
    L.append(f"- {c}: motor {tab[c]['motor']['vereditos']}; linha de base {tab[c]['linha_de_base']['vereditos']}")
open(out_md, "w").write("\n".join(L) + "\n")
print("\n".join(L))
