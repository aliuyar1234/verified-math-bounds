module
public meta import ES7.Compiler
public import ES7.F10.P007

-- Input and propagation plan, SHA-256 5328b0ce524ae8ae355c437a1c2e0101d4ec38b2f963178b88f58432bfc49a74
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.F10 "ES7/Data/F10.bin" 229688 250516
