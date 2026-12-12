module
public meta import ES7.Compiler

-- Input and propagation plan, SHA-256 3271f8c85a5db5dec9acde33ac7b2ff47315ce7055ef927a212ac7c102749e8e
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.header `ES7.J1 "ES7/Data/J1.bin"
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.J1 "ES7/Data/J1.bin" 0 1
