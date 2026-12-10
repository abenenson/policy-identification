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
