module
public meta import ES7.Compiler

-- Input and propagation plan, SHA-256 17b38df1ce469cb83dd6c6c7cf1c43a3b5fae966efadcfba42a0db07fd397e03
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.header `ES7.J3 "ES7/Data/J3.bin"
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.J3 "ES7/Data/J3.bin" 0 1176
