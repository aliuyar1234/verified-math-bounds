import AmbidextrousSofa.Registry

namespace AmbidextrousSofa.IntegerChecks.Case02
open Radix

private def node0 : Branches rows := .terminal ⟨1,40⟩ (audited 342)
private def node1 : Branches rows := .contract (block ⟨1,40⟩ 238 104 (by decide)) node0
private def node2 : Branches rows := .contract (block ⟨0,24⟩ 178 60 (by decide)) node1
private def node3 : Branches rows := .contract (block ⟨0,24⟩ 118 60 (by decide)) node2
private def node4 : Branches rows := .contract (block ⟨0,24⟩ 58 60 (by decide)) node3
private def node5 : Branches rows := .contract (block ⟨0,24⟩ 0 58 (by decide)) node4

def tree : Branches rows := node5

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 0=some 343 := by decide +kernel
theorem size : tree.size=(1,343) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case02

namespace AmbidextrousSofa.IntegerChecks.Case03
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 517)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 459 58 (by decide)) node0
private def node2 : Branches rows := .contract (block ⟨0,24⟩ 401 58 (by decide)) node1
private def node3 : Branches rows := .contract (block ⟨0,24⟩ 343 58 (by decide)) node2

def tree : Branches rows := node3

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 343=some 518 := by decide +kernel
theorem size : tree.size=(1,175) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case03

namespace AmbidextrousSofa.IntegerChecks.Case04
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 630)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 574 56 (by decide)) node0
private def node2 : Branches rows := .contract (block ⟨0,24⟩ 518 56 (by decide)) node1

def tree : Branches rows := node2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 518=some 631 := by decide +kernel
theorem size : tree.size=(1,113) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case04

namespace AmbidextrousSofa.IntegerChecks.Case05
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 739)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 685 54 (by decide)) node0
private def node2 : Branches rows := .contract (block ⟨0,24⟩ 631 54 (by decide)) node1

def tree : Branches rows := node2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 631=some 740 := by decide +kernel
theorem size : tree.size=(1,109) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case05

namespace AmbidextrousSofa.IntegerChecks.Case06
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 794)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 740 54 (by decide)) node0

def tree : Branches rows := node1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 740=some 795 := by decide +kernel
theorem size : tree.size=(1,55) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case06

namespace AmbidextrousSofa.IntegerChecks.Case07
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 849)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 795 54 (by decide)) node0

def tree : Branches rows := node1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 795=some 850 := by decide +kernel
theorem size : tree.size=(1,55) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case07

namespace AmbidextrousSofa.IntegerChecks.Case10
open Radix

private def node0 : Branches rows := .terminal ⟨1,40⟩ (audited 1074)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 1018 56 (by decide)) node0
private def node2 : Branches rows := .contract (block ⟨0,24⟩ 962 56 (by decide)) node1
private def node3 : Branches rows := .contract (block ⟨0,24⟩ 906 56 (by decide)) node2
private def node4 : Branches rows := .contract (block ⟨0,24⟩ 850 56 (by decide)) node3

def tree : Branches rows := node4

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 850=some 1075 := by decide +kernel
theorem size : tree.size=(1,225) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case10

namespace AmbidextrousSofa.IntegerChecks.Case11
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 1183)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 1129 54 (by decide)) node0
private def node2 : Branches rows := .contract (block ⟨0,24⟩ 1075 54 (by decide)) node1

def tree : Branches rows := node2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 1075=some 1184 := by decide +kernel
theorem size : tree.size=(1,109) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case11

namespace AmbidextrousSofa.IntegerChecks.Case12
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 1288)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 1236 52 (by decide)) node0
private def node2 : Branches rows := .contract (block ⟨0,24⟩ 1184 52 (by decide)) node1

def tree : Branches rows := node2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 1184=some 1289 := by decide +kernel
theorem size : tree.size=(1,105) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case12

namespace AmbidextrousSofa.IntegerChecks.Case13
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 1339)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 1289 50 (by decide)) node0

def tree : Branches rows := node1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 1289=some 1340 := by decide +kernel
theorem size : tree.size=(1,51) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case13
