(* End-to-end state transitions on Cadence's actual checked OL program.
   Opt in with OL_CADENCE_TEST=1; argv: source.ol [snapshot-directory]. *)
module C = Oc_core
let i n = C.VInt (Z.of_int n)
let s x = C.VStr x
let b x = C.VBool x
let fact name values = (Lexer.intern name, values)
let read path = let ic = open_in_bin path in Fun.protect ~finally:(fun () -> close_in ic) (fun () -> really_input_string ic (in_channel_length ic))
let rows name db = List.filter_map (fun (r, v) -> if r = Lexer.intern name then Some v else None) db
let require name yes = if not yes then failwith ("Cadence: " ^ name)
let quote t =
  let out = Buffer.create (String.length t + 2) in
  Buffer.add_char out '"';
  String.iter (function '"' -> Buffer.add_string out "\\\"" | '\\' -> Buffer.add_string out "\\\\" | '\n' -> Buffer.add_string out "\\n" | '\r' -> Buffer.add_string out "\\r" | '\t' -> Buffer.add_string out "\\t" | c -> if Char.code c < 32 then Buffer.add_string out (Printf.sprintf "\\u%04x" (Char.code c)) else Buffer.add_char out c) t;
  Buffer.add_char out '"'; Buffer.contents out
let json_value = function C.VInt n -> Z.to_string n | C.VStr t -> quote t | C.VBool v -> string_of_bool v | _ -> "null"
let json_rows vs = "[" ^ String.concat "," (List.map (fun row -> "[" ^ String.concat "," (List.map json_value row) ^ "]") vs) ^ "]"
let () =
  let file = Sys.argv.(1) in
  let p = Elab.compile ~file (read file) in
  require "Cadence page depends only on stored state" (Page_cache.state_only p.Elab.prog);
  let state = ref p.Elab.init in
  let rid = ref 1000 in
  let tick events =
    incr rid;
    let input = fact "tick" [i !rid] :: fact "now" [i !rid; i !rid] :: List.map (fun (name, vs) -> fact name (i !rid :: vs)) events in
    match C.tick 100_000 p.Elab.prog !state (C.add_facts input []) with
    | None -> failwith "Cadence tick did not finish"
    | Some (next, out) -> state := next; out
  in
  let click name pos = tick [name, [s pos]] in ignore click;
  let snapshot name =
    if Array.length Sys.argv > 2 then begin
      let out = tick [] in
      let js = "{\"out\":{" ^ String.concat "," (List.map (fun n -> quote n ^ ":" ^ json_rows (rows n out)) ["node";"text";"attr"]) ^ "}}" in
      let oc = open_out_bin (Filename.concat Sys.argv.(2) (name ^ ".json")) in output_string oc js; close_out oc
    end
  in
  let press name pos = ignore (tick ["click", [s name; i pos]]) in
  let done_ id ok msg = "wire_api_done", [i id; b ok; s msg] in
  let song id pos name = "wire_api_item", [i id; i pos; s ("spotify:track:" ^ String.make 22 'a'); s name; s "Test artist"; s "Test album"; i 180000; s ""; s "track"; s "https://open.spotify.com/track/aaaaaaaaaaaaaaaaaaaaaa"] in
  let out = tick ["boot", []] in
  let boot_id = !rid in
  require "boot launches status" (List.length (rows "exec_input" out) = 1);
  ignore (tick [done_ boot_id true "Connect your library in Settings to get started."; "wire_api_account", [i boot_id; b false]]);
  require "status finishes" (rows "job" !state = []);
  snapshot "settings";
  require "dark appearance is the default" (rows "appearance" !state = [[b true]]);
  press "liked" 0; let request = !rid in
  require "navigation starts one request" (List.length (rows "job" !state) = 1);
  ignore (tick [song (request - 1) 0 "Stale"]);
  require "stale reply cannot populate items" (rows "item" !state = []);
  let data = List.init 70 (fun n -> song request n (Printf.sprintf "Track %02d" n)) in
  ignore (tick (done_ request true "Ready." :: ("wire_api_page", [i request; b true; i 50]) :: data));
  require "row cap" (List.length (rows "item" !state) = 50);
  require "request completes" (rows "job" !state = []);
  ignore (tick ["wire_playback_context", [s "spotify:user:listener:collection"; s "Liked songs"; b false]]);
  snapshot "library";
  press "select" 0;
  require "selection" (rows "selected" !state = [[i 0]]);
  let old_control = rows "command" !state in
  let played = tick ["click", [s "playrow"; i 0]] in let play_id = !rid in
  let payload extra = "{\"action\":\"play_context\",\"arg\":\"\",\"extra\":" ^ quote extra ^ "}" in
  let sent expected out = List.exists (function [_; _; _; _; C.VStr actual] -> actual = expected | _ -> false) (rows "exec_input" out) in
  require "liked song starts full collection at selected track, not standalone playback"
    (rows "command" !state = old_control && sent (payload ("{\"kind\":\"tracks\",\"track\":\"spotify:track:" ^ String.make 22 'a' ^ "\",\"shuffle\":\"keep\"}")) played);
  ignore (tick [done_ play_id true "Playing collection."]);
  require "playing collection preserves cached rows" (List.length (rows "cached_item" !state) = 50);
  let start_collection = tick ["click", [s "playcontext"; i 0]] in let start_id = !rid in
  require "liked Play starts whole collection" (sent (payload "{\"kind\":\"tracks\",\"track\":\"\",\"shuffle\":\"keep\"}") start_collection);
  ignore (tick [done_ start_id true "Playing collection."]);
  let shuffled = tick ["click", [s "shufflecontext"; i 0]] in let shuffle_id = !rid in
  require "liked Shuffle requests collection playback with shuffle" (sent (payload "{\"kind\":\"tracks\",\"track\":\"\",\"shuffle\":\"on\"}") shuffled);
  ignore (tick [done_ shuffle_id true "Playing collection."]);
  ignore (tick ["wire_playback_context", [s "spotify:user:listener:collection"; s "Liked songs"; b true]]);
  press "smartshuffle" 0;
  require "Smart Shuffle help reflects reported mode without sending unsupported controls"
    (rows "playback_context" !state = [[s "spotify:user:listener:collection"; s "Liked songs"; b true]] && rows "command" !state = old_control && rows "job" !state = []);
  snapshot "smart-shuffle";
  press "smartclose" 0;
  ignore (tick ["wire_player_connection", [b false; s "Disconnected"]]);
  require "disconnect clears stale Smart Shuffle status" (rows "playback_context" !state = [[s ""; s ""; b false]]);
  press "nextpage" 0; let page2 = !rid in
  require "old page released" (rows "item" !state = [] && rows "selected" !state = []);
  require "page offset" (List.exists (function [_; _; C.VInt o; _] -> Z.equal o (Z.of_int 50) | _ -> false) (rows "location" !state));
  ignore (tick [done_ page2 false "Rate limited"]);
  require "failure clears busy" (rows "job" !state = [] && rows "notice" !state = [[s "Rate limited"; b true]]);
  let cached = tick ["click", [s "prevpage"; i 0]] in
  require "return restores 50 cached rows with no adapter request" (rows "exec_input" cached = [] && rows "job" !state = [] && List.length (rows "item" !state) = 50);
  press "refresh" 0; let retry = !rid in
  require "explicit refresh keeps existing rows while fetching" (List.length (rows "item" !state) = 50 && rows "job" !state <> []);
  ignore (tick [done_ retry true "Ready."; "wire_api_page", [i retry; b false; i 50]; song retry 0 "First"; song retry 0 "Conflicting duplicate"]);
  require "duplicate input has one deterministic row" (List.length (rows "item" !state) = 1);
  let queue n title = "wire_queue_item", [i n; s ("spotify:track:" ^ String.make 22 'a'); s title; s "Test artist"; i 180000] in
  ignore (tick ["wire_queue_reset", []; queue 0 "First queue"; queue 1 "Second queue"]);
  require "queue populated" (List.length (rows "queued" !state) = 2);
  ignore (tick ["wire_queue_reset", []; queue 0 "Replacement"]);
  require "queue replacement removes old rows and retains replacement" (List.length (rows "queued" !state) = 1 && List.exists (function [_; _; C.VStr "Replacement"; _; _] -> true | _ -> false) (rows "queued" !state));
  press "queue" 0; snapshot "queue";
  let before = rows "player" !state in
  ignore (tick ["wire_playback", [s "Bad volume"; s ""; s ""; s ""; b true; b true; i 0; i 10; i 200; b false; s "off"]]);
  require "invalid player ranges rejected" (rows "player" !state = before);
  let old_command = rows "command" !state in
  ignore (tick ["widget", [s "volume"; i 0; s "change"; s "101"]]);
  require "invalid volume intent rejected" (rows "command" !state = old_command);
  ignore (tick ["widget", [s "volume"; i 0; s "change"; s "37"]]);
  require "volume widget emits player command" (List.exists (function [_; C.VStr "set_volume"; C.VStr "37"] -> true | _ -> false) (rows "command" !state));
  ignore (tick ["wire_playback", [s "Playing"; s ""; s ""; s ""; b true; b true; i 1000; i 180000; i 37; b false; s "off"]]);
  ignore (tick ["widget", [s "seek"; i 0; s "change"; s "45000"]]);
  require "seek widget emits player command" (List.exists (function [_; C.VStr "seek"; C.VStr "45000"] -> true | _ -> false) (rows "command" !state));
  press "devices" 0; let devices = !rid in
  ignore (tick [done_ devices true "Ready."; "wire_api_devices", [i devices]; "wire_api_device", [i devices; i 0; s "dev1"; s "Living room"; b true; b false]]);
  require "devices populated" (List.length (rows "device" !state) = 1);
  snapshot "devices";
  press "settings" 0;
  let device_hit = tick ["click", [s "devices"; i 0]] in
  require "recent device screen makes no API request" (rows "exec_input" device_hit = [] && rows "job" !state = []);
  let job_is a = List.exists (function [_; C.VStr x] -> x = a | _ -> false) (rows "job" !state) in
  press "likerow" 0; let like = !rid in
  require "row like uses the library API" (job_is "save");
  ignore (tick [done_ like true "Saved to your library."]);
  require "successful library edit invalidates cached pages" (rows "cached_item" !state = []);
  let visible = rows "item" !state in
  press "addrow" 0; let choices = !rid in
  require "playlist picker fetches choices without navigating" (job_is "playlist_choices" && rows "item" !state = visible);
  let playlist_uri = "spotify:playlist:" ^ String.make 22 'b' in
  let playlist id = "wire_api_item", [i id; i 0; s playlist_uri; s "Evening"; s "You"; s ""; i 0; s ""; s "playlist"; s ""] in
  ignore (tick [done_ choices true "Ready."; "wire_api_page", [i choices; b false; i 50]; playlist choices]);
  require "playlist choices are separate from library rows" (List.length (rows "playlist_choice" !state) = 1 && rows "item" !state = visible);
  snapshot "playlist-picker";
  press "pickerclose" 0;
  let picker_hit = tick ["click", [s "addrow"; i 0]] in
  require "reopening playlist picker uses cached choices" (rows "exec_input" picker_hit = [] && rows "job" !state = []);
  let added = tick ["click", [s "pickplaylist"; i 0]] in let add_id = !rid in
  let expected = "{\"action\":\"add_playlist\",\"arg\":\"spotify:track:" ^ String.make 22 'a' ^ "\",\"extra\":\"" ^ playlist_uri ^ "\"}" in
  require "picker adds the selected song to the chosen playlist" (List.exists (function [_; _; _; _; C.VStr payload] -> payload = expected | _ -> false) (rows "exec_input" added));
  ignore (tick [done_ add_id false "No playlist permission"]);
  require "failed add leaves picker available to retry" (List.exists (function [_; _; C.VBool true; _] -> true | _ -> false) (rows "picker" !state));
  press "pickplaylist" 0; let add_retry = !rid in
  ignore (tick [done_ add_retry true "Added to playlist."]);
  require "successful add closes picker and invalidates choices" (rows "picker" !state = [[s ""; s ""; b false; i 0]] && rows "playlist_choice" !state = []);
  press "unlikerow" 0; let unlike = !rid in
  require "row unlike uses the library removal API" (job_is "unsave");
  ignore (tick [done_ unlike true "Removed from your library."]);
  let search name = tick ["submitted", [s "search"; i 0]; "field", [s "query"; s name]] in
  let fill name =
    let out = search name in let id = !rid in
    require "uncached route starts browse request" (List.length (rows "exec_input" out) = 1);
    ignore (tick (done_ id true "Ready." :: ("wire_api_page", [i id; b false; i 10]) :: List.init 50 (fun n -> song id n (name ^ " " ^ string_of_int n))))
  in
  for n = 0 to 7 do fill ("Cache" ^ string_of_int n) done;
  require "eight cached pages retain at most 400 rows" (List.length (rows "cached_item" !state) = 400 && List.length (rows "cached_page" !state) = 8);
  let hit = search "Cache0" in
  require "cache hit restores the requested page immediately" (rows "exec_input" hit = [] && List.exists (function [_; _; C.VStr "Cache0 0"; _; _; _; _; _; _] -> true | _ -> false) (rows "item" !state));
  fill "Cache8";
  let has_cached name = List.exists (function [_; _; C.VStr x; _; _; _; _; _] -> x = name | _ -> false) (rows "cached_page" !state) in
  require "LRU eviction retains recently used page" (has_cached "Cache0" && not (has_cached "Cache1") && List.length (rows "cached_item" !state) = 400);
  let start = Unix.gettimeofday () in
  for n = 0 to 99 do
    let out = search (if n mod 2 = 0 then "Cache0" else "Cache8") in
    require "warm navigation never starts an adapter" (rows "exec_input" out = [] && rows "job" !state = []);
    ignore (tick [])
  done;
  let milliseconds = (Unix.gettimeofday () -. start) *. 1000. /. 100. in
  Printf.printf "100 warm screen switches: %.2f ms mean for transition + page derivation; zero adapter requests; 400 cached rows\n%!" milliseconds;
  snapshot "cached-library";
  press "playrow" 0;
  require "search result playback remains a standalone track" (rows "job" !state = [] && List.exists (function [_; C.VStr "play"; _] -> true | _ -> false) (rows "command" !state));
  let cached_rows = rows "cached_item" !state and library_rows = rows "item" !state in
  let theme_out = tick ["click", [s "theme"; i 0]] in
  require "theme switches without fetching or invalidating cached music"
    (rows "appearance" !state = [[b false]] && rows "exec_input" theme_out = [] && rows "cached_item" !state = cached_rows && rows "item" !state = library_rows);
  snapshot "light-library";
  press "theme" 0;
  require "theme switches back to dark" (rows "appearance" !state = [[b true]]);
  press "settings" 0; snapshot "cached-settings";
  press "queue" 0; snapshot "cached-queue";
  press "refresh" 0; let refresh = !rid in
  require "refresh bypasses cache without blanking content" (job_is "browse" && List.length (rows "item" !state) = 50);
  ignore (tick [done_ refresh true "Ready."; "wire_api_page", [i refresh; b false; i 10]]);
  require "empty response replaces prior page and cache rows" (rows "item" !state = []);
  ignore (search "Cache0");
  let empty_hit = search "Cache8" in
  require "empty cached pages are real hits" (rows "exec_input" empty_hit = [] && rows "item" !state = []);
  rid := !rid + 300001;
  let expired = search "Cache0" in let expired_id = !rid in
  require "five-minute expiry fetches fresh data" (List.length (rows "exec_input" expired) = 1 && job_is "browse");
  ignore (tick [done_ expired_id false "Offline"]);
  ignore (tick ["wire_playback", [s "Current song"; s "Test artist"; s ("spotify:track:" ^ String.make 22 'a'); s ""; b true; b true; i 1000; i 180000; i 37; b false; s "off"]]);
  press "likeplaying" 0; let playing_like = !rid in
  require "playing song can be liked directly" (job_is "save");
  ignore (tick [done_ playing_like true "Saved."]);
  require "edits clear all retained cached rows" (rows "cached_item" !state = []);
  press "addplaying" 0; let playing_choices = !rid in
  require "playing song can open the playlist picker" (job_is "playlist_choices");
  ignore (tick [done_ playing_choices true "Ready."; "wire_api_page", [i playing_choices; b false; i 50]; playlist playing_choices]);
  snapshot "playing-picker";
  press "pickerclose" 0;
  press "logout" 0; let logout = !rid in
  ignore (tick [done_ logout true "Signed out"; "wire_api_account", [i logout; b false]]);
  require "logout clears library" (rows "item" !state = [] && rows "account" !state = [[b false]]);
  require "logout clears screen and playlist caches" (rows "cached_item" !state = [] && rows "playlist_choice" !state = []);
  press "theme" 0;
  ignore (tick ["boot", []]); let reboot = !rid in
  ignore (tick [done_ reboot true "Ready."; "wire_api_account", [i reboot; b false]]);
  require "startup preserves the saved light appearance" (rows "appearance" !state = [[b false]]);
  let cache = Page_cache.create () and page_evaluations = ref 0 in
  let cached_page n check = Page_cache.resolve ~check cache ~prog:p.Elab.prog ~state:!state
    ~compute:(fun () ->
      incr page_evaluations;
      Option.map snd (C.tick 100_000 p.Elab.prog !state
        (C.norm [fact "tick" [i n]; fact "now" [i n; i n]]))) in
  let first_page = cached_page 90000 false in
  require "page renders" (first_page <> None);
  for n = 90001 to 90020 do require "unchanged state reuses page" (cached_page n false = first_page) done;
  require "20 quiet ticks evaluate the page only once" (!page_evaluations = 1);
  ignore (cached_page 999999 true);
  require "real Cadence cached page agrees with a fresh clock tick" (!page_evaluations = 2);
  print_endline "Spoltify: state-transition and page-cache checks passed; rendered snapshots use actual OL output"
