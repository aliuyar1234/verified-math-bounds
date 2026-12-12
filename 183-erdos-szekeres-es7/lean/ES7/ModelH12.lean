import ES7.FixedCompiler
import ES7.H12
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.proveSources `ES7.H12 16 "ES7/Data/H12"
namespace ES7.H12

theorem excluded (D : Fixed 16) : False := unsat (meaning D) (satisfies D)

end ES7.H12
