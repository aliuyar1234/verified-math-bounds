module
public meta import ES7.Compiler
public import ES7.F8.P019

-- Input and propagation plan, SHA-256 68fe6a2f3e9c29e4af0512593da724bc1083e6da1068fbbae73beedb1be88f90
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.F8 "ES7/Data/F8.bin" 494947 496735
