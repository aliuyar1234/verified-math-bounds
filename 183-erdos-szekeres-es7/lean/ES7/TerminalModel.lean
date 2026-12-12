import ES7.FixedCompiler
import ES7.T24.Input
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.proveSources `ES7.T24 0 "ES7/Data/T24"
