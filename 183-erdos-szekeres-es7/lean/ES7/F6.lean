module
public meta import ES7.Compiler
public import ES7.F6.P000

-- Input and propagation plan, SHA-256 2feda9e882e86c7fa1fcafc592bb3c5f151c7ea6680d2bbd008e039253de6fd5
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard `ES7.F6 "ES7/Data/F6.bin" 36454 47681
