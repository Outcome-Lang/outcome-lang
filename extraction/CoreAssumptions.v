(** Reproducible assumption audit of Outcome Lang's core language, static
    verifiers, cost bounds, incremental evaluation, parallel/partitioned
    execution, replication, codec, and proof cache theorems.
    Every command below must print "Closed under the global context". *)
From OC Require Import Safety Termination Props Temporal Static Answers
  Live Flow CostCheck IncrProof Parallel Partition Replica Share Codec
  Keep Surface Cache.
From OC Require Demand GirLookup GirSimp Reuse CostRoute.

Print Assumptions Safety.tick_eq.
Print Assumptions Safety.tick_sound.
Print Assumptions Termination.tick_terminates.
Print Assumptions Termination.tick_state_sorted.
Print Assumptions Props.tick_props.
Print Assumptions Props.reach_props.
Print Assumptions Props.reach_outputs.
Print Assumptions Props.lia_cert_ok_sound.
Print Assumptions Props.refutation_ok_sound.
Print Assumptions Temporal.tick_next.
Print Assumptions Temporal.reach_next.
Print Assumptions Static.tick_keys.
Print Assumptions Static.reach_keys.
Print Assumptions Answers.tick_answers.
Print Assumptions Answers.reach_answers.
Print Assumptions Live.lcheck_sound.
Print Assumptions Live.eventually_met.
Print Assumptions Flow.tick_ni.
Print Assumptions Flow.run_ni.
Print Assumptions Flow.flow_check_sound.
Print Assumptions CostCheck.sandbox_tick.
Print Assumptions CostCheck.sandbox_new.
Print Assumptions IncrProof.itick_spec.
Print Assumptions Parallel.commit_serial.
Print Assumptions Parallel.commit_progress.
Print Assumptions Partition.sched_serial.
Print Assumptions Replica.replica_correct.
Print Assumptions Replica.scoped_correct.
Print Assumptions Share.share_all_correct.
Print Assumptions Codec.cd_roundtrip.
Print Assumptions Codec.prog_cd.
Print Assumptions Keep.tick_keeps.
Print Assumptions Surface.tr_sprop_ok.
Print Assumptions Cache.props_ok_c_sound.
Print Assumptions Cache.next_ok_c_sound.
Print Assumptions Cache.derived_keys_ok_c_sound.
Print Assumptions Cache.state_keys_ok_c_sound.
Print Assumptions Cache.answers_ok_c_sound.
Print Assumptions Demand.tick_dm.
Print Assumptions Demand.ticks_dm.
Print Assumptions GirSimp.simp_prog_eq.
Print Assumptions GirLookup.lk_codec_load.
Print Assumptions GirLookup.lk_codec_tick.
Print Assumptions Reuse.tick_reuse.
Print Assumptions Reuse.reuse_req_ok_ren.
Print Assumptions CostRoute.pick_full_case_matches.
Print Assumptions CostRoute.routed_tick_eq.
Print Assumptions CostRoute.routed_sandbox_tick.
