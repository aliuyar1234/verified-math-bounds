module
public meta import ES7.Compiler
public import ES7.J6.P004

-- Input and propagation plan, SHA-256 d6b02f4707731bfb83a4c349140e4ab2e47f765b17275583eb9238081dbedffb
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.J6 "ES7/Data/J6.bin" 148653 171487
