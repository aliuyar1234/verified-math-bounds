module
public meta import ES7.Compiler
public import ES7.J8.P002

-- Input and propagation plan, SHA-256 1101229ba25da85430784a5392d1a2c163b1e7e86f8762223047fb59528554a1
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.J8 "ES7/Data/J8.bin" 92122 106180
