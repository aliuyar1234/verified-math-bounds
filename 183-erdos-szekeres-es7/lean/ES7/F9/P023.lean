module
public meta import ES7.Compiler
public import ES7.F9.P022

-- Input and propagation plan, SHA-256 370916bc4afc2e781bd1d216af65761694062cc92a53cdfbfc0993b1b7496586
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.F9 "ES7/Data/F9.bin" 581609 605628
