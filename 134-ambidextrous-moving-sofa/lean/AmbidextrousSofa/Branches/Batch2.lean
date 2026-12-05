import AmbidextrousSofa.Registry

namespace AmbidextrousSofa.IntegerChecks.Case24
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2244)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 2192 52 (by decide)) node0
private def node2 : Branches rows := .contract (block ⟨0,24⟩ 2140 52 (by decide)) node1
private def node3 : Branches rows := .contract (block ⟨0,24⟩ 2088 52 (by decide)) node2

def tree : Branches rows := node3

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2088=some 2245 := by decide +kernel
theorem size : tree.size=(1,157) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case24

namespace AmbidextrousSofa.IntegerChecks.Case25
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2345)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 2295 50 (by decide)) node0
private def node2 : Branches rows := .contract (block ⟨0,24⟩ 2245 50 (by decide)) node1

def tree : Branches rows := node2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2245=some 2346 := by decide +kernel
theorem size : tree.size=(1,101) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case25

namespace AmbidextrousSofa.IntegerChecks.Case26
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2394)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 2346 48 (by decide)) node0

def tree : Branches rows := node1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2346=some 2395 := by decide +kernel
theorem size : tree.size=(1,49) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case26

namespace AmbidextrousSofa.IntegerChecks.Case27
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2395)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2395=some 2396 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case27

namespace AmbidextrousSofa.IntegerChecks.Case28
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2396)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2396=some 2397 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case28

namespace AmbidextrousSofa.IntegerChecks.Case29
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2397)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2397=some 2398 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case29

namespace AmbidextrousSofa.IntegerChecks.Case30
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2398)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2398=some 2399 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case30

namespace AmbidextrousSofa.IntegerChecks.Case31
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2399)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2399=some 2400 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case31

namespace AmbidextrousSofa.IntegerChecks.Case32
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2496)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 2448 48 (by decide)) node0
private def node2 : Branches rows := .contract (block ⟨0,24⟩ 2400 48 (by decide)) node1

def tree : Branches rows := node2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2400=some 2497 := by decide +kernel
theorem size : tree.size=(1,97) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case32

namespace AmbidextrousSofa.IntegerChecks.Case33
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2589)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 2543 46 (by decide)) node0
private def node2 : Branches rows := .contract (block ⟨0,24⟩ 2497 46 (by decide)) node1

def tree : Branches rows := node2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2497=some 2590 := by decide +kernel
theorem size : tree.size=(1,93) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case33
