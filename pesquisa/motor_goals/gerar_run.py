"""Gera o arquivo Lean de um lote do motor (1: elos, 2: obrigações e hipóteses, 3: descarga dos 158).
Uso: python3 -I gerar_run.py fecho.txt alvos.txt saida.json lote"""
import sys
fecho, alvos, saida, lote = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
mods = [l.strip() for l in open(fecho) if l.strip()]
out = ['import MotorCore'] + [f'import {m}' for m in mods]
if lote == '2':
    out += ['namespace ATK.MotorAlvos',
            '/-- B3 (registro): critério de explosão da enstrofia no modelo genuíno. -/',
            'def B3 : Prop := ATK.Conditional.NavierStokes.EnstrophyBlowupCriterion ATK.LigacaoNS.modeloNS',
            '/-- B4 (registro): Cook–Levin no modelo genuíno. -/',
            'def B4 : Prop := ATK.Conditional.PvsNP.CookLevin ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT',
            '/-- O1m (registro): D_N → 0. -/',
            'def O1m : Prop := Filter.Tendsto ATK.Conditional.Riemann.DN Filter.atTop (nhds 0)',
            'end ATK.MotorAlvos']
if lote == '3':
    import os
    aqui = os.path.dirname(os.path.abspath(__file__))
    out.append(open(os.path.join(aqui, 'Descarga.lean.tail')).read())
    out.append(f'#descarregar "{aqui}/condicionais.txt" "{aqui}/provas_descarga.txt" "{saida}"')
else:
    out.append(f'#motor_goals "{alvos}" "{saida}"')
print('\n'.join(out))
