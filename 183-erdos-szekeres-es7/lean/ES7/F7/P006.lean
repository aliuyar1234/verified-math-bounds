module
public meta import ES7.Compiler
public import ES7.F7.P005

-- Input and propagation plan, SHA-256 e9bc19072eaeefcf0894e352b685e5e945e6d635e2f56a763793209a4758e9a6
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.F7 "ES7/Data/F7.bin" 164591 186474
