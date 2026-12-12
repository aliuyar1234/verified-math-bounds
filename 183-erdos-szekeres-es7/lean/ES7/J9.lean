module
public meta import ES7.Compiler

-- Input and propagation plan, SHA-256 e5b672fa5ace5f533b38d881c72fab24f5027b4f8c09f740b2ce5d091ec0d17a
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.header `ES7.J9 "ES7/Data/J9.bin"
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.J9 "ES7/Data/J9.bin" 0 37322
