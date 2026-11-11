(* Deployment budget, in indexed row references per carried evaluator.
   The core proves the same tick for every budget; zero disables promotion. *)
let rows () = match Sys.getenv_opt "OL_SECONDARY_INDEX_ROWS" with
  | None -> 65536
  | Some s ->
      match int_of_string_opt s with
      | Some n when n >= 0 -> n
      | _ -> invalid_arg "OL_SECONDARY_INDEX_ROWS must be a nonnegative integer (0 disables secondary indexes)"
