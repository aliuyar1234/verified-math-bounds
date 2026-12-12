import ES7.FixedCompiler
import ES7.ContactLogic
import ES7.J8.Input
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.proveSources `ES7.J8 208 "ES7/Data/J8"
