module
public meta import ES7.Compiler

-- Input and propagation plan, SHA-256 456ffacc1ef21b62dc59c6aa5d8c9ff7e8a0ead284524da6eed96d1827c337b7
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.header `ES7.K10 "ES7/Data/K10.bin"
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.K10 "ES7/Data/K10.bin" 0 5063
