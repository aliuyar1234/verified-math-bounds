import AmbidextrousSofa.Registry

namespace AmbidextrousSofa.IntegerChecks.Case34
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2590)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2590=some 2591 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case34

namespace AmbidextrousSofa.IntegerChecks.Case35
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2591)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2591=some 2592 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case35

namespace AmbidextrousSofa.IntegerChecks.Case36
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2592)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2592=some 2593 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case36

namespace AmbidextrousSofa.IntegerChecks.Case37
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2593)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2593=some 2594 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case37

namespace AmbidextrousSofa.IntegerChecks.Case38
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2594)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2594=some 2595 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case38

namespace AmbidextrousSofa.IntegerChecks.Case39
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2595)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2595=some 2596 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case39

namespace AmbidextrousSofa.IntegerChecks.Case40
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2684)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 2640 44 (by decide)) node0
private def node2 : Branches rows := .contract (block ⟨0,24⟩ 2596 44 (by decide)) node1

def tree : Branches rows := node2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2596=some 2685 := by decide +kernel
theorem size : tree.size=(1,89) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case40

namespace AmbidextrousSofa.IntegerChecks.Case41
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2727)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 2685 42 (by decide)) node0

def tree : Branches rows := node1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2685=some 2728 := by decide +kernel
theorem size : tree.size=(1,43) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case41

namespace AmbidextrousSofa.IntegerChecks.Case42
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2728)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2728=some 2729 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case42

namespace AmbidextrousSofa.IntegerChecks.Case43
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2729)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2729=some 2730 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case43
