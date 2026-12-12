module
public meta import ES7.Compiler

-- Input and propagation plan, SHA-256 816d29c949c735841c59d1cf6f2bd4f9b7dc7317e7d18e863aca0b4b4623f4cc
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.header `ES7.F3 "ES7/Data/F3.bin"
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.F3 "ES7/Data/F3.bin" 0 1
