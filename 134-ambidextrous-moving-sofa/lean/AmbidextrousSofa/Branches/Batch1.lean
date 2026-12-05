import AmbidextrousSofa.Registry

namespace AmbidextrousSofa.IntegerChecks.Case14
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 1390)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 1340 50 (by decide)) node0

def tree : Branches rows := node1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 1340=some 1391 := by decide +kernel
theorem size : tree.size=(1,51) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case14

namespace AmbidextrousSofa.IntegerChecks.Case15
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 1391)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 1391=some 1392 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case15

namespace AmbidextrousSofa.IntegerChecks.Case16
open Radix

private def node0 : Branches rows := .terminal ⟨1,40⟩ (audited 1710)
private def node1 : Branches rows := .contract (block ⟨1,40⟩ 1614 96 (by decide)) node0
private def node2 : Branches rows := .contract (block ⟨0,24⟩ 1558 56 (by decide)) node1
private def node3 : Branches rows := .contract (block ⟨0,24⟩ 1502 56 (by decide)) node2
private def node4 : Branches rows := .contract (block ⟨0,24⟩ 1446 56 (by decide)) node3
private def node5 : Branches rows := .contract (block ⟨0,24⟩ 1392 54 (by decide)) node4

def tree : Branches rows := node5

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 1392=some 1711 := by decide +kernel
theorem size : tree.size=(1,319) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case16

namespace AmbidextrousSofa.IntegerChecks.Case17
open Radix

private def node0 : Branches rows := .terminal ⟨1,40⟩ (audited 1927)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 1873 54 (by decide)) node0
private def node2 : Branches rows := .contract (block ⟨0,24⟩ 1819 54 (by decide)) node1
private def node3 : Branches rows := .contract (block ⟨0,24⟩ 1765 54 (by decide)) node2
private def node4 : Branches rows := .contract (block ⟨0,24⟩ 1711 54 (by decide)) node3

def tree : Branches rows := node4

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 1711=some 1928 := by decide +kernel
theorem size : tree.size=(1,217) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case17

namespace AmbidextrousSofa.IntegerChecks.Case18
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2032)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 1980 52 (by decide)) node0
private def node2 : Branches rows := .contract (block ⟨0,24⟩ 1928 52 (by decide)) node1

def tree : Branches rows := node2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 1928=some 2033 := by decide +kernel
theorem size : tree.size=(1,105) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case18

namespace AmbidextrousSofa.IntegerChecks.Case19
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2083)
private def node1 : Branches rows := .contract (block ⟨0,24⟩ 2033 50 (by decide)) node0

def tree : Branches rows := node1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2033=some 2084 := by decide +kernel
theorem size : tree.size=(1,51) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case19

namespace AmbidextrousSofa.IntegerChecks.Case20
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2084)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2084=some 2085 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case20

namespace AmbidextrousSofa.IntegerChecks.Case21
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2085)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2085=some 2086 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case21

namespace AmbidextrousSofa.IntegerChecks.Case22
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2086)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2086=some 2087 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case22

namespace AmbidextrousSofa.IntegerChecks.Case23
open Radix

private def node0 : Branches rows := .terminal ⟨0,24⟩ (audited 2087)

def tree : Branches rows := node0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem serials : tree.scan 2087=some 2088 := by decide +kernel
theorem size : tree.size=(1,1) := by decide +kernel

end AmbidextrousSofa.IntegerChecks.Case23
