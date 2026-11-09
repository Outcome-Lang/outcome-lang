use "std/headless.ol".
use "std/json.ol".
host_print(rid,json_string(text ++ from_byte(0)) ++ "\n") :- host_event(rid,"host_boot"),host_boot(rid),host_argument(rid,0,text).
host_print(rid,show(n) ++ ":" ++ show(byte(from_byte(n),0)) ++ "\n") :- host_event(rid,"host_boot"),host_boot(rid),host_argument(rid,pos,raw),pos>0,some(n)=int(raw).
host_exit(rid,0) :- host_event(rid,"host_boot"),host_boot(rid).
