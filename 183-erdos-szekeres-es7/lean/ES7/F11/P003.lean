module
public meta import ES7.Compiler
public import ES7.F11.P002

-- Input and propagation plan, SHA-256 0907d73e04c70bb0296ab6332b36b887a92ec1e24ab671f0f0bfc0d086f2ecda
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.F11 "ES7/Data/F11.bin" 102331 122082
