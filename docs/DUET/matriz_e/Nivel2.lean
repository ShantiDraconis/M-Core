import ATKExtra
open Lean Meta
-- Nível 2: existe constante (def/teorema/instância) cujo tipo final é uma das hipóteses empacotadas, sem hipótese própria?
def heads : List Name := [`ATK.ProdTN.ArithmeticTotalPositiveKernel, `ATK.MissingParameters.ParamK,
  `ATK.Discovery.Produtores.HabitanteCotaLog, `ATK.Discovery.Produtores.HabitanteContracao,
  `ATK.Oraculo.FolhasAbertas, `ATK.ClosedMathReal.Lacunas, `ATK.ClosedMathReal.LacunasQ,
  `ATK.ClosedMathRotas.LacunasSemMW, `ATK.GlobalClosureGate.TerminalWitnesses,
  `ATK.Oraculo.LEGI.OriginalTerminalTerms, `ATK.Oraculo.LEGI.FolhasLEGI, `ATK.Oraculo.LEGI.OpenMathLEGI,
  `ATK.Oraculo.LEGI.KnownBridgesLEGI, `ATK.FinalRootClayBeal.ObrigacoesNovas,
  `ATK.FinalRootClayBeal.TeoremasConhecidos, `ATK.CadeiaCompleta.Pontes, `ATK.ObrigacoesMinimas.Obrigacoes,
  `ATK.ConcreteTerminalCertificate.ConcreteFive, `ATK.ObligationChains.Beal_Caixas,
  `ATK.FinalRoot.Produtores, `ATK.FinalRoot.PontesRestantes, `ATK.BealCompleto.ExclusaoResidualFinal,
  `ATK.BealFermatDescent.ExclusaoResidualDescidaQ4Exact, `ATK.BealFermatDescent.ExclusaoResidualDescidaQ4Filtered,
  `ATK.BealFermatDescent.ExclusaoResidualDescidaFullSpectrumSixSixTwo, `ATK.BealDarmonMerel.DarmonMerel,
  `ATK.BridgeReduction.FLTPrimosGeCinco, `ATK.Conditional.Beal.GCDLowerBoundSmallExponents,
  `ATK.BealProdutores931.CheckBelow, `FermatLastTheorem, `ATK.Termos.RH.produtor, `ATK.Termos.Beal.produtor]
run_meta do
  let env ← getEnv
  let hs := heads.filter env.contains
  IO.println s!"cabeças: {hs.length}/{heads.length}; faltam {heads.filter (!env.contains ·)}"
  let cands := env.constants.map₁.fold (fun acc n ci => if n.getRoot == `ATK && !n.isInternal then acc.push (n, ci) else acc) #[]
  for (n, ci) in cands do
    if ci matches .inductInfo _ || ci matches .ctorInfo _ || ci matches .recInfo _ then continue
    let r ← try forallTelescope ci.type fun xs body => do
        let some h := body.getAppFn.constName? | return none
        unless hs.contains h do return none
        let mut k : Array String := #[]
        for x in xs do
          let t ← inferType x
          if (← isClass? t).isNone then
            if (← isProp t) then k := k.push (toString (t.getAppFn.constName?.getD `_))
            else if let some c := t.getAppFn.constName? then
              if (env.find? c).any (·.isInductive) && isStructure env c && hs.contains c then k := k.push (toString c)
        return some (h, k)
      catch _ => pure none
    if let some (h, k) := r then IO.println s!"{h}\t{n}\t{k.size}\t{k.toList}"
