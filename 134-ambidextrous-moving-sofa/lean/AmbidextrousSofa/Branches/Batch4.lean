import AmbidextrousSofa.Registry

namespace AmbidextrousSofa.IntegerChecks.Case44
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2730)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2730=some 2731 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case44

namespace AmbidextrousSofa.IntegerChecks.Case45
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2731)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2731=some 2732 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case45

namespace AmbidextrousSofa.IntegerChecks.Case46
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2732)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2732=some 2733 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case46

namespace AmbidextrousSofa.IntegerChecks.Case47
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2733)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2733=some 2734 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case47

namespace AmbidextrousSofa.IntegerChecks.Case48
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2778)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 2734 44 (by decide)) node0

def tree : Branches rows := node1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2734=some 2779 := by decide +kernel
theorem size : tree.size=(1,45) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case48

namespace AmbidextrousSofa.IntegerChecks.Case49
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2821)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 2779 42 (by decide)) node0

def tree : Branches rows := node1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2779=some 2822 := by decide +kernel
theorem size : tree.size=(1,43) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case49

namespace AmbidextrousSofa.IntegerChecks.Case50
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2822)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2822=some 2823 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case50

namespace AmbidextrousSofa.IntegerChecks.Case51
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2823)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2823=some 2824 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case51

namespace AmbidextrousSofa.IntegerChecks.Case52
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2824)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2824=some 2825 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case52

namespace AmbidextrousSofa.IntegerChecks.Case53
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2825)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2825=some 2826 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case53
