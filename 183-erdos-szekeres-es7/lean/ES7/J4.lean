module
public meta import ES7.Compiler

-- Input and propagation plan, SHA-256 35adf54dec4f6c4bbdd40229f7a63d9b1a92662d35418916c747711507b5ed67
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.header `ES7.J4 "ES7/Data/J4.bin"
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.J4 "ES7/Data/J4.bin" 0 8062
