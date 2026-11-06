(** * Standalone extraction of the delegation authority.

    All authority checks below are executable definitions proved in Rocq.
    Only standard extraction realizations are used: native strings and exact
    Zarith integers. In particular, security numbers are never machine ints.
    Naturals retain their inductive representation; they are only traversal
    fuel, and cannot overflow when receiving untrusted requests. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlZBigInt ExtrOcamlNativeString.
From OC Require Import Delegation Coordination CoordinationImpl DelegationProtocol DelegationJournal.

Extraction Language OCaml.
Extraction "runtime/delegation/delegation_core.ml"
  grant_eqb memberb subsetb grant_wfb liveb activeb root_ok
  check_edge check_chain child_ok eligible
  coord_init coord_apply coord_event_apply coord_replay coord_effects
  coord_budget_used coord_uses_used coord_validb coord_authenticate
  impl_init impl_apply impl_abs
  protocol_init protocol_apply protocol_init_impl protocol_apply_impl protocol_headers
  journal_config_matches journal_start journal_raise_time journal_prepare journal_accept
  journal_replay journal_handle.
