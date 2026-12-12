import ES7.FixedCompiler
import ES7.K10
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.proveSources `ES7.K10 14 "ES7/Data/K10"
namespace ES7.K10

theorem excluded (D : Fixed 14) : False := unsat (meaning D) (satisfies D)

end ES7.K10
