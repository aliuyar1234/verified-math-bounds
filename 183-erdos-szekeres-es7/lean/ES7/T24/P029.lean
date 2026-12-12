module
public meta import ES7.Compiler
public import ES7.T24.P028

-- Input and propagation plan, SHA-256 c46eb8fdcfe4eaa8e0b518337dd46f68b903c3164a68d4416d623eb657f71aaf
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.T24 "ES7/Data/T24.bin" 1022814 1055345
