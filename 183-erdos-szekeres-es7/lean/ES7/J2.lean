module
public meta import ES7.Compiler

-- Input and propagation plan, SHA-256 08aa239c9e39525d47e60a6a9ec7350312c5d2228c69eba3efaec86bc7b53475
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.header `ES7.J2 "ES7/Data/J2.bin"
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.J2 "ES7/Data/J2.bin" 0 189
