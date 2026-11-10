open Olhost
open Common
module C=Oc_core
let fact name xs=name,xs
let vstr s=C.VStr s
let vbool b=C.VBool b
let event id ok value =
  let raw=cap 1048576(json value)in
  fact "host_result_raw"[vstr id;vbool ok;vstr raw]::
  List.map(fun(path,kind,text)->fact "host_field_raw"[vstr id;vstr path;vstr kind;vstr text])(Json_fields.fields value)
let main ()=
  Sys.catch_break true;Gc.set{(Gc.get())with minor_heap_size=32768;space_overhead=40};
  let argv=Array.to_list Sys.argv|>List.tl in
  match argv with
  | ["--bridge";socket]->Framing.bridge socket;0
  | bundle::rest->
      let rec parse roots args=function
      | "--mount"::spec::xs->
          let at=String.index spec '='in
          let name=String.sub spec 0 at and dir=String.sub spec(at+1)(String.length spec-at-1)in
          if not(Sys.file_exists dir)then mkdir dir;parse((name,Unix.realpath dir)::roots)args xs
      | "--"::xs->roots,List.rev args@xs
      | value::xs->parse roots(value::args)xs
      | []->roots,List.rev args in
      let roots,args=parse[][]rest in
      let ports=Ports.create roots and machine=Machine.create bundle in
      protect(fun()->
        let pending=Queue.create()and stopped=ref None in
        Queue.add("host_boot",fact "host_boot_raw"[]::List.mapi(fun i v->fact "host_argument_raw"[Machine.vint i;vstr v])args)pending;
        while !stopped=None && not(Queue.is_empty pending)do
          check(Queue.length pending<=128) "host event queue limit";
          let kind,facts=Queue.take pending in
          if env "OL_HOST_TRACE" ""="1"then(
            let id=match List.assoc_opt "host_result_raw"facts with Some(C.VStr id::_)->id|_->""in
            Printf.eprintf"host event %d %s %s\n%!"(machine.rid+1)kind id);
          let effects=Machine.step machine kind facts in
          (* A failure/exit tick cannot also release OS effects. *)
          let exiting=List.exists(fun(name,_)->name="host_exit")effects in
          List.iter(fun(name,values)->match name,values with
          | "host_request",_ when exiting->()
          | "host_request",[_;C.VStr _;C.VStr "event.emit";C.VStr argument]->
              let value=Json_fields.parse argument in
              let values=List.map(function
                | `String s->vstr s | `Int n->Machine.vint n | `Bool b->vbool b
                | _->invalid_arg "emitted event requires primitive columns") (list(get "values" value)) in
              let name=text(get "relation" value)in Queue.add(optional "kind" name text value,[fact name values])pending
          | "host_request",[_;C.VStr id;C.VStr operation;C.VStr argument]->
              let response=try event id true(Ports.perform ports operation(Json_fields.parse argument))
                with Sys.Break->fact "host_interrupt_raw"[]::event id false(obj["error",str "cancelled"])
                | ex->event id false(obj["error",str(Printexc.to_string ex)])in
              Queue.add("host_result",response)pending
          | "host_print",[_;C.VStr value]->safe_output value
          | "host_exit",[_;C.VInt code]->stopped:=Some(Big_int_Z.int_of_big_int code)
          | _->())effects;
          if machine.steps mod 128=0 then Gc.full_major()
        done;
        match !stopped with Some n->n|None->invalid_arg "OL program stopped without an exit effect")
        (fun()->
          Ports.close ports;
          if env "OL_HOST_METRICS" ""="1"then(
            let peak=try read_file ~limit:65536 "/proc/self/status"|>String.split_on_char '\n'|>
              List.find(fun line->String.starts_with ~prefix:"VmHWM:"line)|>fun line->String.trim(String.sub line 6(String.length line-6))
              with _->"unavailable"in
            Printf.eprintf"OL_HOST_METRICS %s\n%!"(json(obj["ticks",num machine.steps;"wasm_peak_bytes",num machine.memory_peak;"rss_peak",str peak]))))
  | []->prerr_endline "usage: ol-headless PROGRAM.bundle --mount NAME=DIR -- APP_ARGS";2
let ()=try exit(main())with ex->prerr_endline("ol-headless: "^Printexc.to_string ex);exit 1
