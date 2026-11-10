// Decode JSON through a host effect and print the decoded message on its reply.
// Effects complete on later ticks; the result id connects them to the request.
use "std/headless.ol".
use "std/json.ol".
host_request(rid, "decode", "json.decode", json_object([json_member("text", json_string("{\"message\":\"hello from OL\"}"))])) :- host_boot(rid).
host_print(rid, text ++ "\n") :- host_field(rid, "decode", "/message", "string", text).
host_exit(rid, 0) :- host_result(rid, "decode", true, _).
host_exit(rid, 1) :- host_result(rid, "decode", false, _).
