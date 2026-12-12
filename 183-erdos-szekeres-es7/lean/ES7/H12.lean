module
public meta import ES7.Compiler

-- Input and propagation plan, SHA-256 7b9f4a56faabfd802f0642fb2760402ed2cfe0b4466328771783f8a19dbb2762
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.header `ES7.H12 "ES7/Data/H12.bin"
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.H12 "ES7/Data/H12.bin" 0 3487
