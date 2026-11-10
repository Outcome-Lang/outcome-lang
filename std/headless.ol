// Tagged, bounded headless events. Correlation is established by these OL rules.
input tick(rid: int) { checked key (). }
input host_event(rid: int, kind: str) { checked key (). }
input host_boot_raw(rid: int) { checked key (). }
input host_argument_raw(rid: int, pos: int, value: str) { checked key pos. }
input host_result_raw(rid: int, id: str, ok: bool, data: str) { checked key (). }
input host_field_raw(rid: int, id: str, path: str, kind: str, value: str) { checked key path. }
input host_interrupt_raw(rid: int) { checked key (). }
view host_boot(rid: int) { key (). always host_event(rid,"host_boot"). }
view host_argument(rid: int, pos: int, value: str) { key pos. always host_event(rid,"host_boot"). }
view host_result(rid: int, id: str, ok: bool, data: str) { key (). always host_event(rid,"host_result"). }
view host_field(rid: int, id: str, path: str, kind: str, value: str) {
 key path. always host_event(rid,"host_result"). always host_result(rid,id,_,_).
}
view host_interrupt(rid: int) { key (). }
host_boot(rid) :- host_event(rid,"host_boot"), host_boot_raw(rid).
host_argument(rid,pos,value) :- host_event(rid,"host_boot"), host_boot(rid), host_argument_raw(rid,pos,value).
host_result(rid,id,ok,data) :- host_event(rid,"host_result"), host_result_raw(rid,id,ok,data).
host_field(rid,id,path,kind,value) :- host_event(rid,"host_result"), host_result(rid,id,_,_), host_field_raw(rid,id,path,kind,value).
host_interrupt(rid) :- host_event(rid,_), host_interrupt_raw(rid).
output host_request(rid: int, id: str, operation: str, arguments: str) { key (rid, id). }
output host_print(rid: int, text: str)
output host_exit(rid: int, code: int) { key rid. always code >= 0 && code <= 255. }

