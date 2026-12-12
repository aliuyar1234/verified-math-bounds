module
public meta import ES7.Compiler

-- Input and propagation plan, SHA-256 4127c09c234a49d30f1cfb70d742431a0c77260215980276c7494f092e3ecd2f
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.header `ES7.F5 "ES7/Data/F5.bin"
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.F5 "ES7/Data/F5.bin" 0 6962
