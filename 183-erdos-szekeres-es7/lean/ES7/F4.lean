module
public meta import ES7.Compiler

-- Input and propagation plan, SHA-256 7cc702ca34def384d90ed0691bf78334d0868f48b8d0be4e214fe831c84fce08
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.header `ES7.F4 "ES7/Data/F4.bin"
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.F4 "ES7/Data/F4.bin" 0 457
