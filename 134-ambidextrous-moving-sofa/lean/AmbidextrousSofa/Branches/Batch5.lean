import AmbidextrousSofa.Registry

namespace AmbidextrousSofa.IntegerChecks.Case54
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2826)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2826=some 2827 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case54

namespace AmbidextrousSofa.IntegerChecks.Case55
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2827)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2827=some 2828 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case55

namespace AmbidextrousSofa.IntegerChecks.Case56
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2872)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 2828 44 (by decide)) node0

def tree : Branches rows := node1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2828=some 2873 := by decide +kernel
theorem size : tree.size=(1,45) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case56

namespace AmbidextrousSofa.IntegerChecks.Case57
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2873)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2873=some 2874 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case57

namespace AmbidextrousSofa.IntegerChecks.Case58
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2874)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2874=some 2875 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case58

namespace AmbidextrousSofa.IntegerChecks.Case59
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2875)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2875=some 2876 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case59

namespace AmbidextrousSofa.IntegerChecks.Case60
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2876)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2876=some 2877 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case60

namespace AmbidextrousSofa.IntegerChecks.Case61
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2877)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2877=some 2878 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case61

namespace AmbidextrousSofa.IntegerChecks.Case62
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2878)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2878=some 2879 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case62

namespace AmbidextrousSofa.IntegerChecks.Case63
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2879)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2879=some 2880 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case63
