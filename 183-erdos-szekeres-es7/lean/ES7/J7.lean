module
public meta import ES7.Compiler
public import ES7.J7.P005

-- Input and propagation plan, SHA-256 4c27a8ca2c76fc5c593a7479ada72d0ba3d8aa82df60a7c3e79915c8aaf1366d
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.J7 "ES7/Data/J7.bin" 171752 181978
