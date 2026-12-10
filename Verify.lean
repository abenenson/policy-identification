module

import PolicyIdentification

#print axioms PolicyIdentification.Execution.interpreter_identification_iff
#print axioms PolicyIdentification.Execution.interpreter_identification_iff_rational
#print axioms PolicyIdentification.Execution.weight_eq_of_runAgree
#print axioms PolicyIdentification.TwoPlayers.interpreter_identification_iff
#print axioms PolicyIdentification.TwoPlayers.interpreter_identification_iff_rational
#print axioms PolicyIdentification.TwoPlayers.fixed_causal_choice_iff
#print axioms PolicyIdentification.TwoPlayers.evidential_gain_two
#print axioms PolicyIdentification.TwoPlayers.fixed_evidential_choice_iff
#print axioms PolicyIdentification.Execution.edge_threshold_by_size
#print axioms PolicyIdentification.Execution.free_causal_choice_iff
#print axioms PolicyIdentification.Execution.free_evidential_choice_iff
#print axioms PolicyIdentification.Execution.evidential_ceiling
#print axioms PolicyIdentification.Execution.causal_budget_at_price
#print axioms PolicyIdentification.Execution.evidential_budget_at_price
#print axioms PolicyIdentification.Execution.evidential_ceiling_attained
#print axioms PolicyIdentification.Execution.identification_by_size
#print axioms PolicyIdentification.HiddenLaw.weight_eq_of_episode
#print axioms PolicyIdentification.HiddenLaw.identification_iff
#print axioms PolicyIdentification.HiddenLaw.fits_iff_vertices
#print axioms PolicyIdentification.HiddenLaw.fits_iff_unlimited
#print axioms PolicyIdentification.HiddenLaw.two_player_recovery
#print axioms PolicyIdentification.HiddenLaw.rareFair_difference
#print axioms PolicyIdentification.HiddenLaw.singleton_recovery
#print axioms PolicyIdentification.HiddenLaw.all_but_one_recovery
#print axioms PolicyIdentification.HiddenLaw.insufficient_installations
#print axioms PolicyIdentification.HiddenLaw.values_of_local_entry
#print axioms PolicyIdentification.HiddenLaw.command_values
#print axioms PolicyIdentification.HiddenLaw.entry_from_two_roots
#print axioms PolicyIdentification.HiddenLaw.two_root_values
#print axioms PolicyIdentification.Skew.identification_iff
#print axioms PolicyIdentification.Skew.command_gains
#print axioms PolicyIdentification.Skew.fixed_choice_iff

#print axioms PolicyIdentification.Execution.interpreter_causal_choices_iff
#print axioms PolicyIdentification.Execution.fixed_reversal
#print axioms PolicyIdentification.Execution.fixed_joint_reversal
#print axioms PolicyIdentification.Execution.fixed_evidential_choice_iff
#print axioms PolicyIdentification.Execution.fixed_causal_choice_iff
#print axioms PolicyIdentification.Execution.interpreter_evidential_choices_iff
#print axioms PolicyIdentification.Execution.choice_reversals
#print axioms PolicyIdentification.Execution.interpreter_policy_values_eq

#print axioms PolicyIdentification.Execution.root_step
#print axioms PolicyIdentification.Execution.root_channel
#print axioms PolicyIdentification.Execution.root_mass
#print axioms PolicyIdentification.Execution.subcall_mass
#print axioms PolicyIdentification.Execution.terminates
#print axioms PolicyIdentification.Execution.marked_endpoint

#print axioms PolicyIdentification.Execution.listReturns_eq_prod
#print axioms PolicyIdentification.Execution.episode_eq_jointMass
#print axioms PolicyIdentification.Execution.weight_eq_of_repeated_quartets
#print axioms PolicyIdentification.Execution.weight_eq_of_repeated_moments

#print axioms PolicyIdentification.mean_pair
#print axioms PolicyIdentification.mean_four
#print axioms PolicyIdentification.Agree.fourth_off

#print axioms PolicyIdentification.fourth_trace
#print axioms PolicyIdentification.Agree.fourth_eq

#print axioms PolicyIdentification.signed_permutation
#print axioms PolicyIdentification.weight_eq_of_agree

#print axioms PolicyIdentification.identification_iff
#print axioms PolicyIdentification.identification_iff_rational
#print axioms PolicyIdentification.Triangle.agree
#print axioms PolicyIdentification.triangle_counterexample

#print axioms PolicyIdentification.Triangle.quartet_gap
#print axioms PolicyIdentification.Triangle.half_quartet
#print axioms PolicyIdentification.Triangle.triangle_hit
#print axioms PolicyIdentification.Triangle.triangle_evidential_gain
#print axioms PolicyIdentification.Triangle.half_evidential_gain
#print axioms PolicyIdentification.Triangle.reversal
#print axioms PolicyIdentification.Triangle.quartet_distinguishes
#print axioms PolicyIdentification.Triangle.evidential_reversal
#print axioms PolicyIdentification.Triangle.half_joint_reversal
#print axioms PolicyIdentification.Triangle.joint_reversal

#print axioms PolicyIdentification.Experiment.leafMass_eq_mixture
#print axioms PolicyIdentification.Experiment.leafMass_eq_of_agree

#print axioms PolicyIdentification.Execution.leafLaw_eq_of_runAgree
#print axioms PolicyIdentification.Execution.transcriptLaw_eq_of_runAgree
#print axioms PolicyIdentification.Execution.mixedTranscriptLaw_probability
#print axioms PolicyIdentification.Execution.mixedTranscriptLaw_eq
#print axioms PolicyIdentification.Execution.transcript_reversal
#print axioms PolicyIdentification.Execution.infinite_choice_reversals
#print axioms PolicyIdentification.Execution.joint_transcript_reversal
#print axioms PolicyIdentification.Execution.fixed_joint_transcript_reversal

#print axioms PolicyIdentification.Execution.root_entry_step
#print axioms PolicyIdentification.Execution.hit_eq_root_entry
#print axioms PolicyIdentification.Execution.hit_le_budget

#print axioms PolicyIdentification.Execution.replace_profile
#print axioms PolicyIdentification.Execution.success_eq
#print axioms PolicyIdentification.Execution.causal_gain_entry

#print axioms PolicyIdentification.Routing.causal_gain
#print axioms PolicyIdentification.Routing.evidential_gain
#print axioms PolicyIdentification.Routing.causal_gain_le_evidential_gain
#print axioms PolicyIdentification.Routing.policy_values_eq
#print axioms PolicyIdentification.Routing.weight_eq_of_causal_choices

#print axioms PolicyIdentification.Routing.channel_eq_hit_mul_diag
#print axioms PolicyIdentification.Routing.recover_diagonal

#print axioms PolicyIdentification.SelfLoops.firstHit_erase
#print axioms PolicyIdentification.SelfLoops.root_erase
#print axioms PolicyIdentification.SelfLoops.episode_erase
#print axioms PolicyIdentification.SelfLoops.entry_erase
#print axioms PolicyIdentification.SelfLoops.command_erase
#print axioms PolicyIdentification.SelfLoops.value_erase
#print axioms PolicyIdentification.SelfLoops.choices_iff
#print axioms PolicyIdentification.SelfLoops.identification_iff
#print axioms PolicyIdentification.SelfLoops.diagonal_fiber
#print axioms PolicyIdentification.SelfLoops.raw_not_identified
#print axioms PolicyIdentification.AdaptiveWitness.passive
#print axioms PolicyIdentification.AdaptiveWitness.list_eq
#print axioms PolicyIdentification.AdaptiveWitness.command_terminates
#print axioms PolicyIdentification.AdaptiveWitness.reversal
#print axioms PolicyIdentification.AdaptiveWitness.TwoCalls.passive
#print axioms PolicyIdentification.AdaptiveWitness.TwoCalls.reversal

open PolicyIdentification ProgramEquilibrium SignType in
example {n : ℕ} {p : ℝ} (Q R : PolicyIdentification.Routing (Fin n) p)
    (h : Execution.RunAgree Q R 4 3) : Execution.causal Q = Execution.causal R :=
  (Execution.interpreter_policy_values_eq Q R (by decide) (by decide) h).1

open PolicyIdentification SignType in
example : sign (-2 : ℝ) = .neg := by norm_num

#print axioms PolicyIdentification.Execution.interpreter_ladder
#print axioms PolicyIdentification.Execution.every_target
#print axioms PolicyIdentification.Execution.all_but_one_target
#print axioms PolicyIdentification.Execution.one_target_of_three
#print axioms PolicyIdentification.Execution.one_target_of_many
#print axioms PolicyIdentification.Execution.interpreter_design_ladder
#print axioms PolicyIdentification.Execution.interpreter_design_ladder_above_third
#print axioms PolicyIdentification.Execution.interpreter_pair_condition
#print axioms PolicyIdentification.Execution.interpreter_design_one_target
#print axioms PolicyIdentification.Execution.interpreter_design_one_source
#print axioms PolicyIdentification.Execution.interpreter_pair_condition_any_law
#print axioms PolicyIdentification.Execution.interpreter_law_free_iff
#print axioms PolicyIdentification.Execution.interpreter_common_sign
#print axioms PolicyIdentification.Execution.activeRunAgree_iff
#print axioms PolicyIdentification.Execution.designRunAgree_iff
#print axioms PolicyIdentification.Execution.substitute_profile
#print axioms PolicyIdentification.Execution.substitute_singleton
#print axioms PolicyIdentification.Active.ladder
#print axioms PolicyIdentification.Active.ladder_zero
#print axioms PolicyIdentification.Active.ladder_one
#print axioms PolicyIdentification.Active.ladder_two
#print axioms PolicyIdentification.Active.ladder_three
#print axioms PolicyIdentification.Active.design_ladder
#print axioms PolicyIdentification.Active.design_ladder_above_third
#print axioms PolicyIdentification.Active.exists_third_design_witness
#print axioms PolicyIdentification.Active.design_two
#print axioms PolicyIdentification.Active.design_three
#print axioms PolicyIdentification.Active.pair_condition_iff
#print axioms PolicyIdentification.Active.design_one_target_iff
#print axioms PolicyIdentification.Active.design_one_source_iff
#print axioms PolicyIdentification.Active.channel_eq_of_one_source
#print axioms PolicyIdentification.Active.law_free_iff
#print axioms PolicyIdentification.Active.exists_common_sign_witness
#print axioms PolicyIdentification.Active.weight_eq_of_all
#print axioms PolicyIdentification.Active.weight_eq_of_one
#print axioms PolicyIdentification.Active.weight_eq_of_two
#print axioms PolicyIdentification.Active.weight_eq_of_design
#print axioms PolicyIdentification.Active.weight_eq_of_covered
#print axioms PolicyIdentification.Active.weight_eq_of_covered_any_law
#print axioms PolicyIdentification.Active.channel_eq_of_gram_of_hit
#print axioms PolicyIdentification.Active.channel_eq_of_cross_of_hit
#print axioms PolicyIdentification.Active.channel_eq_of_twins
#print axioms PolicyIdentification.Active.exists_third_witness
#print axioms PolicyIdentification.Active.DesignAgree.cut_passive
#print axioms PolicyIdentification.Active.weight_eq_of_isolating_design
#print axioms PolicyIdentification.Execution.interpreter_three_chain
#print axioms PolicyIdentification.Execution.interpreter_prefix_chain
#print axioms PolicyIdentification.Execution.interpreter_three_design
#print axioms PolicyIdentification.HiddenLaw.complete_pair_laws
#print axioms PolicyIdentification.HiddenLaw.values_of_pairs
#print axioms PolicyIdentification.Execution.singleton_design_iff
#print axioms PolicyIdentification.Execution.singleton_command_value
#print axioms PolicyIdentification.Execution.absorption_contrast
#print axioms PolicyIdentification.Execution.covered_command_gain
#print axioms PolicyIdentification.Execution.covered_command_values

open PolicyIdentification in
example {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 0 < p) (hsmall : p ≤ 1/3)
    (Q R : PolicyIdentification.Routing (Fin n) p)
    (h : Execution.DesignRunAgree (Active.prefixDesign n) Q R 2 1) : Q.weight = R.weight :=
  (Execution.interpreter_prefix_chain hn hp hsmall 2 1).2 ⟨by decide, by decide⟩ Q R h
#print axioms PolicyIdentification.Active.weight_eq_of_one_row
#print axioms PolicyIdentification.Active.pair_cut_cross
#print axioms PolicyIdentification.Execution.interpreter_four_design
#print axioms PolicyIdentification.Execution.two_repeat_iff
#print axioms PolicyIdentification.Execution.three_player_classification
#print axioms PolicyIdentification.Execution.one_root_proposal_reversal
#print axioms PolicyIdentification.Execution.covered_proposal_choice_iff
#print axioms PolicyIdentification.Execution.singleton_abstract_iff
#print axioms PolicyIdentification.Active.DesignAgree.row_eq_of_minimal
#print axioms PolicyIdentification.Active.DesignAgree.cut_gram
#print axioms PolicyIdentification.Active.cut_eq_of_rows
#print axioms PolicyIdentification.Active.Peel.row_eq
#print axioms PolicyIdentification.Active.Peel.notMem_of_twin
#print axioms PolicyIdentification.Active.weight_eq_of_peel
#print axioms PolicyIdentification.Active.design_peel_iff
#print axioms PolicyIdentification.Active.peel_of_one_source
#print axioms PolicyIdentification.Execution.interpreter_design_peel
#print axioms PolicyIdentification.Active.exists_minimal_below
#print axioms PolicyIdentification.Active.peel_of_isolating
#print axioms PolicyIdentification.Active.peel_of_union_closed
#print axioms PolicyIdentification.Active.weight_eq_of_at_most_four
#print axioms PolicyIdentification.Execution.four_player_classification
#print axioms PolicyIdentification.Execution.classification_up_to_four
#print axioms PolicyIdentification.Execution.down_closed_classification
