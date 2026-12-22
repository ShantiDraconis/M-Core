import ATK.ObligationChains

/-!
Grafo das cadeias de elos, gerado do ambiente do kernel (não à mão).

Para cada teorema de cadeia, imprime em JSON os elos abertos (definições `Prop` de
`ATK.ObligationChains` listadas em `abertos`) que aparecem no seu **tipo** (as hipóteses que
faltam) e as constantes `ATK.*` que o seu **valor** usa (os elos já aceitos). Uso (em atk-kernel/):

    lake env lean scripts/ChainGraph.lean > ../registro/CHAIN_GRAPH.json
-/

open Lean Elab Command

def abertos : List Name :=
  [``ATK.ObligationChains.RH_TN, ``ATK.ObligationChains.RH_Edrei, ``ATK.ObligationChains.RH_CD3,
   ``ATK.ObligationChains.RH_DInf, ``ATK.ObligationChains.Beal_Caixas,
   ``ATK.ObligationChains.NS_Desigualdade]

def cadeias : List Name :=
  [``ATK.ObligationChains.rh_de_tn, ``ATK.ObligationChains.rh_iff_tn,
   ``ATK.ObligationChains.nao_rh_de_menor, ``ATK.ObligationChains.tn_janela,
   ``ATK.ObligationChains.tn_cd3, ``ATK.ObligationChains.nao_rh_de_janela,
   ``ATK.ObligationChains.rh_de_dinf, ``ATK.ObligationChains.dinf_iff_tn,
   ``ATK.ObligationChains.beal_de_caixas, ``ATK.ObligationChains.caixa4,
   ``ATK.ObligationChains.ns_dado_pequeno, ``ATK.ObligationChains.testemunhaFinalRoot]

def q (n : Name) : String := "\"" ++ n.toString ++ "\""

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut rows : Array String := #[]
  for c in cadeias do
    match env.find? c with
    | none => rows := rows.push ("  {\"cadeia\": " ++ q c ++ ", \"erro\": \"ausente\"}")
    | some ci =>
      let tyC := ci.type.getUsedConstants
      let hip := abertos.filter fun a => tyC.contains a
      let valC := ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      let usa := (valC.filter fun n => (`ATK).isPrefixOf n && !abertos.contains n).toList.eraseDups
      rows := rows.push ("  {\"cadeia\": " ++ q c ++ ", \"elos_abertos_no_tipo\": [" ++
        ", ".intercalate (hip.map q) ++ "], \"usa\": [" ++ ", ".intercalate (usa.map q) ++ "]}")
  IO.println ("{\"schema\": \"mcore.chain-graph.v1\", \"gerado_por\": \"atk-kernel/scripts/ChainGraph.lean\",\n \"abertos\": [" ++ ", ".intercalate (abertos.map q) ++ "],\n \"cadeias\": [\n" ++ ",\n".intercalate rows.toList ++ "\n]}")
