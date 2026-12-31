-- Auditoria dos 7 módulos que compilaram em e801ec7 sem #print axioms no próprio arquivo.
import ATK.CovarianciaPeriodica
import ATK.FechamentoDual
import ATK.LeisDependencia
import ATK.VonKoch.CotaImplicaRH
import ATK.DuaisRaizes
import ATK.VarianciaPeriodica
import ATK.JanelaPeriodica
-- ATK.CovarianciaPeriodica: 6 teoremas
#print axioms ATK.CovarianciaPeriodica.sum_range_cast_id
#print axioms ATK.CovarianciaPeriodica.sum_range_cast_sq
#print axioms ATK.CovarianciaPeriodica.sum_centrado
#print axioms ATK.CovarianciaPeriodica.sum_centrado_sq
#print axioms ATK.CovarianciaPeriodica.soma_grade
#print axioms ATK.CovarianciaPeriodica.cov_discreta
-- ATK.FechamentoDual: 72 teoremas
#print axioms ATK.FechamentoDual.verd_pos
#print axioms ATK.FechamentoDual.verd_neg
#print axioms ATK.FechamentoDual.iter_zero
#print axioms ATK.FechamentoDual.iter_succ
#print axioms ATK.FechamentoDual.mem_F
#print axioms ATK.FechamentoDual.mem_R
#print axioms ATK.FechamentoDual.mem_passo
#print axioms ATK.FechamentoDual.sub_passo
#print axioms ATK.FechamentoDual.passo_mono
#print axioms ATK.FechamentoDual.iter_mono_succ
#print axioms ATK.FechamentoDual.iter_mono
#print axioms ATK.FechamentoDual.sub_iter
#print axioms ATK.FechamentoDual.passo_valido
#print axioms ATK.FechamentoDual.iter_valido
#print axioms ATK.FechamentoDual.consequencia_semantica
#print axioms ATK.FechamentoDual.iter_consistente
#print axioms ATK.FechamentoDual.card_le_of_consistente
#print axioms ATK.FechamentoDual.card_lit
#print axioms ATK.FechamentoDual.card_le_dois
#print axioms ATK.FechamentoDual.card_iter_ge
#print axioms ATK.FechamentoDual.convergencia_de_cota
#print axioms ATK.FechamentoDual.convergencia
#print axioms ATK.FechamentoDual.convergencia_consistente
#print axioms ATK.FechamentoDual.estavel_depois
#print axioms ATK.FechamentoDual.estavel_de_le
#print axioms ATK.FechamentoDual.pontoFixo_eq_iter
#print axioms ATK.FechamentoDual.pontoFixo_estavel
#print axioms ATK.FechamentoDual.mem_pontoFixo
#print axioms ATK.FechamentoDual.pontoFixo_consistente
#print axioms ATK.FechamentoDual.pontoFixo_fechado
#print axioms ATK.FechamentoDual.iter_sub_fechado
#print axioms ATK.FechamentoDual.pontoFixo_minimo
#print axioms ATK.FechamentoDual.pontoFixo_isLeast
#print axioms ATK.FechamentoDual.justifica_valida
#print axioms ATK.FechamentoDual.justifica_de_novo
#print axioms ATK.FechamentoDual.mem_iter_nasc
#print axioms ATK.FechamentoDual.nasc_le
#print axioms ATK.FechamentoDual.nasc_eq_zero_iff
#print axioms ATK.FechamentoDual.existe_justificativa
#print axioms ATK.FechamentoDual.justifica_usado
#print axioms ATK.FechamentoDual.usado_nasc_lt
#print axioms ATK.FechamentoDual.usado_bemFundado
#print axioms ATK.FechamentoDual.nao_circular
#print axioms ATK.FechamentoDual.fechamento_eixos
#print axioms ATK.FechamentoDual.fechamento_eixos_oito
#print axioms ATK.FechamentoDual.convergencia_oito
#print axioms ATK.FechamentoDual.aberto_estavel
#print axioms ATK.FechamentoDual.pontoFixo_mono_base
#print axioms ATK.FechamentoDual.mem_C
#print axioms ATK.FechamentoDual.sub_C
#print axioms ATK.FechamentoDual.C_sub_C
#print axioms ATK.FechamentoDual.C_mono
#print axioms ATK.FechamentoDual.C_idem
#print axioms ATK.FechamentoDual.gera_univ
#print axioms ATK.FechamentoDual.existe_gerador
#print axioms ATK.FechamentoDual.mu_atingido
#print axioms ATK.FechamentoDual.mu_le
#print axioms ATK.FechamentoDual.mu_le_n
#print axioms ATK.FechamentoDual.essenciais_sub
#print axioms ATK.FechamentoDual.card_essenciais_le_mu
#print axioms ATK.FechamentoDual.compressao
#print axioms ATK.FechamentoDual.gera_de_representantes
#print axioms ATK.FechamentoDual.equivalentes_trans
#print axioms ATK.FechamentoDual.C_valido
#print axioms ATK.FechamentoDual.C_modelo
#print axioms ATK.FechamentoDual.C_completo
#print axioms ATK.FechamentoDual.contramodelo
#print axioms ATK.FechamentoDual.iter_vazio
#print axioms ATK.FechamentoDual.C_vazio
#print axioms ATK.FechamentoDual.essenciais_vazio
#print axioms ATK.FechamentoDual.mu_vazio
#print axioms ATK.FechamentoDual.mu_vazio_oito
-- ATK.LeisDependencia: 13 teoremas
#print axioms ATK.LeisDependencia.dual
#print axioms ATK.LeisDependencia.anti_iff_not_eliminador
#print axioms ATK.LeisDependencia.bifurcacao
#print axioms ATK.LeisDependencia.inconsistente
#print axioms ATK.LeisDependencia.transporte
#print axioms ATK.LeisDependencia.dominacao
#print axioms ATK.LeisDependencia.equivalencia
#print axioms ATK.LeisDependencia.redundante
#print axioms ATK.LeisDependencia.instancia
#print axioms ATK.LeisDependencia.particao
#print axioms ATK.LeisDependencia.particao_residuo
#print axioms ATK.LeisDependencia.todas_append
#print axioms ATK.LeisDependencia.compressao
-- ATK.VonKoch.CotaImplicaRH: 26 teoremas
#print axioms ATK.VonKoch.cota_real
#print axioms ATK.VonKoch.psi_sub_isBigO
#print axioms ATK.VonKoch.f_loc
#print axioms ATK.VonKoch.f_top
#print axioms ATK.VonKoch.f_bot
#print axioms ATK.VonKoch.M_differentiableAt
#print axioms ATK.VonKoch.M_convergent
#print axioms ATK.VonKoch.sum_vonMangoldt_eq_psi
#print axioms ATK.VonKoch.sum_norm_isBigO
#print axioms ATK.VonKoch.M_eq_integral
#print axioms ATK.VonKoch.integrableOn_M
#print axioms ATK.VonKoch.integral_cpow_neg
#print axioms ATK.VonKoch.LSeries_vonMangoldt_eq_M
#print axioms ATK.VonKoch.F1_eq
#print axioms ATK.VonKoch.F1_eventuallyEq
#print axioms ATK.VonKoch.F1_continuousAt_one
#print axioms ATK.VonKoch.F1_differentiable
#print axioms ATK.VonKoch.F1_two_ne_zero
#print axioms ATK.VonKoch.deriv_zeta_eq
#print axioms ATK.VonKoch.identidade_re_gt_one
#print axioms ATK.VonKoch.analyticOnNhd_M
#print axioms ATK.VonKoch.identidade
#print axioms ATK.VonKoch.zeta_ne_zero
#print axioms ATK.VonKoch.rh_de_cota
#print axioms ATK.VonKoch.sum_range_eq_psi
#print axioms ATK.VonKoch.rh_de_cota_vonKoch1901
-- ATK.DuaisRaizes: 3 teoremas
#print axioms ATK.DuaisRaizes.rh_refutacao_iff
#print axioms ATK.DuaisRaizes.rh_bifurcacao
#print axioms ATK.DuaisRaizes.rh_exclusao
-- ATK.VarianciaPeriodica: 12 teoremas
#print axioms ATK.VarianciaPeriodica.harm_le
#print axioms ATK.VarianciaPeriodica.um_mais_log_sq_le
#print axioms ATK.VarianciaPeriodica.inv_sqrt_le
#print axioms ATK.VarianciaPeriodica.sum_inv_sqrt_le
#print axioms ATK.VarianciaPeriodica.F_add_mul
#print axioms ATK.VarianciaPeriodica.soma_periodos
#print axioms ATK.VarianciaPeriodica.media_cov
#print axioms ATK.VarianciaPeriodica.V_eq
#print axioms ATK.VarianciaPeriodica.S_le
#print axioms ATK.VarianciaPeriodica.V_le_S
#print axioms ATK.VarianciaPeriodica.S_le_oito
#print axioms ATK.VarianciaPeriodica.V_le_linear
-- ATK.JanelaPeriodica: 8 teoremas
#print axioms ATK.JanelaPeriodica.abs_F_le
#print axioms ATK.JanelaPeriodica.abs_G_le
#print axioms ATK.JanelaPeriodica.G_add
#print axioms ATK.JanelaPeriodica.G_add_mul
#print axioms ATK.JanelaPeriodica.soma_periodo_desloc
#print axioms ATK.JanelaPeriodica.soma_q_periodos
#print axioms ATK.JanelaPeriodica.janela_le
#print axioms ATK.JanelaPeriodica.janela_le_linear
