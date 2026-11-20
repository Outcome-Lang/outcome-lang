(* Deployment budget, in indexed row references per carried evaluator.
   The core proves the same tick for every budget; zero disables promotion.
   The default, 2^20, admits the index of a relation of up to about a million
   rows. An index refers to each row of its relation once and a relation has
   at most one, so below the budget the indexes cost a fraction of the state
   they index (bench/apps/secondary-budget-2026-11-16.md); the budget caps
   that cost for larger states. The earlier 65,536 dropped the index of a
   100,000-row relation read by an equality on every tick (#236). *)
let default_rows = 1_048_576

let rows () = match Sys.getenv_opt "OL_SECONDARY_INDEX_ROWS" with
  | None -> default_rows
  | Some s ->
      match int_of_string_opt s with
      | Some n when n >= 0 -> n
      | _ -> invalid_arg "OL_SECONDARY_INDEX_ROWS must be a nonnegative integer (0 disables secondary indexes)"
