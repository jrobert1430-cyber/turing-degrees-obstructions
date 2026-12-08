import TuringObstructions

-- SyntaxBase
#print axioms TuringObstructions.Formula.prenex_and_closed
#print axioms TuringObstructions.Formula.prenexNeg_sound

-- LermanShoreKP (Lerman–Shore 1988 Σ₂ lower bound from logic-free LermanKPPoset)
#print axioms TuringObstructions.LermanShoreKP.eval_qf_of_order_iso
#print axioms TuringObstructions.LermanShoreKP.LermanKPPoset.kleene_post_end_extension
#print axioms TuringObstructions.LermanShoreKP.LermanKPPoset.toSigma2Homogeneity
#print axioms TuringObstructions.LermanShoreKP.no_nonzero_sigma2_definable
#print axioms TuringObstructions.LermanShoreKP.no_nonzero_sigma2_definable_of_lerman_kp

-- Level2And3 (Props S/T/E, Lemmas P/IS, DirectSumOmega, Theorem Z, AmalgamMin, Full Theorem A, Jump non-Σ₂)
#print axioms TuringObstructions.Level2And3.sigma_n_singleton_imp_pi_n
#print axioms TuringObstructions.Level2And3.sigma_n_func_imp_pi_n
#print axioms TuringObstructions.Level2And3.fMinimalNoSMC_inPi2
#print axioms TuringObstructions.Level2And3.eval_fMinimalNoSMC_iff
#print axioms TuringObstructions.Level2And3.pi2_transfer
#print axioms TuringObstructions.Level2And3.initial_segment_kp_transfer
#print axioms TuringObstructions.Level2And3.DirectSumOmega.incl_is_ideal
#print axioms TuringObstructions.Level2And3.DirectSumOmega.incl_disjoint_meet
#print axioms TuringObstructions.Level2And3.theorem_Z_direct_sum_zero_round
#print axioms TuringObstructions.Level2And3.sigma2_no_nonzero_least
#print axioms TuringObstructions.Level2And3.sigma2_no_nonzero_least_inSigma2
#print axioms TuringObstructions.Level2And3.no_greatest_of_continuum_and_countable_cones
#print axioms TuringObstructions.Level2And3.universal_minimal_degree_pi2
#print axioms TuringObstructions.Level2And3.universal_minimal_degree_inPi2
#print axioms TuringObstructions.Level2And3.AmalgamMin.embed_atom
#print axioms TuringObstructions.Level2And3.AmalgamMin.embed_le_iff
#print axioms TuringObstructions.Level2And3.AmalgamMin.embed_is_ideal
#print axioms TuringObstructions.Level2And3.no_nonzero_inSigma2_definable_of_lerman_kp
#print axioms TuringObstructions.Level2And3.jump_relation_not_sigma2
#print axioms TuringObstructions.Level2And3.AmalgamUSL.bStar_closed
#print axioms TuringObstructions.Level2And3.AmalgamUSL.embed_le_iff
#print axioms TuringObstructions.Level2And3.AmalgamUSL.embed_comm_L
#print axioms TuringObstructions.Level2And3.AmalgamUSL.embed_is_ideal
#print axioms TuringObstructions.Level2And3.AmalgamUSL.universal_finite_cone_degree_pi2
#print axioms TuringObstructions.Level2And3.AmalgamUSL.universal_finite_cone_degree_inPi2

-- Level2Confinement (Shore's countable Π₂ class C_ω, Thms W/L, Q'' tau, Prop B, Totality Lemma)
#print axioms TuringObstructions.Level2Confinement.cOmega_inPi2
#print axioms TuringObstructions.Level2Confinement.eval_cOmega_iff
#print axioms TuringObstructions.Level2Confinement.countable_pi2_class_with_nonzero
#print axioms TuringObstructions.Level2Confinement.isMinimalCover_inSigma2
#print axioms TuringObstructions.Level2Confinement.eval_isMinimalCover_iff
#print axioms TuringObstructions.Level2Confinement.hasSMC_inSigma2
#print axioms TuringObstructions.Level2Confinement.eval_hasSMC_iff
#print axioms TuringObstructions.Level2Confinement.pi2_witness_confinement
#print axioms TuringObstructions.Level2Confinement.bounded_pi2_transfer_iff
#print axioms TuringObstructions.Level2Confinement.tau_inSigma2
#print axioms TuringObstructions.Level2Confinement.eval_tau_iff
#print axioms TuringObstructions.Level2Confinement.tau_false_of_end_extension
#print axioms TuringObstructions.Level2Confinement.sigma5_budget
#print axioms TuringObstructions.Level2Confinement.totality_inPi2_of_sigma1_graph
#print axioms TuringObstructions.Level2Confinement.totality_inPi3_of_sigma2_graph

-- Sigma1Obstruction (Lemmas C/D, Theorem 3.A, Countable-Admissible Coordinate Shrinkability, Theorem R, 0-Round Obstruction)
#print axioms TuringObstructions.Sigma1Obstruction.lemma_C_shrinking
#print axioms TuringObstructions.Sigma1Obstruction.lemma_D_growing
#print axioms TuringObstructions.Sigma1Obstruction.theorem_3A_sigma1_bridge_nogo
#print axioms TuringObstructions.Sigma1Obstruction.coordinate_config_shrinkable
#print axioms TuringObstructions.Sigma1Obstruction.theorem_R_principal_and_iso
#print axioms TuringObstructions.Sigma1Obstruction.theorem_R_persistence_along
#print axioms TuringObstructions.Sigma1Obstruction.theorem_R_persistence
#print axioms TuringObstructions.Sigma1Obstruction.zero_round_ideal_coding_obstruction

-- NonVacuity (Explicit Nonempty Consistency Witnesses for All Obstruction Interfaces)
#print axioms TuringObstructions.NonVacuity.nonempty_independentColumnFamily
#print axioms TuringObstructions.NonVacuity.PowModFin.lsExt_holds
#print axioms TuringObstructions.NonVacuity.nonempty_LSExt
#print axioms TuringObstructions.NonVacuity.nonempty_zeroRoundIdealCoding
#print axioms TuringObstructions.NonVacuity.nonempty_routeBModel
