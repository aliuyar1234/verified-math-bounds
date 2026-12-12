module
public meta import ES7.Compiler
public import ES7.J5.P000

-- Input and propagation plan, SHA-256 e09e6c3436bd54e2ddbba3309fb1cb1d085646f7af0b27b374dc257b4f48e1fd
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.J5 "ES7/Data/J5.bin" 36504 43133
