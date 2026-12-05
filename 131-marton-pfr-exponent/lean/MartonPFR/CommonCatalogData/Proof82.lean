import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source410 : OrdinarySource := .rule 13 2730 (.cyclic d4535 d4538 d4539 d3916 d3907 #[[8],[0,1,8],[0,2,8],[0,3,8],[4],[0,8],[5],[6],[7]] #[[0,5],[1,5],[2,5],[3,5],[4],[6],[7],[8],[0]])
theorem checked410 : source410.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source411 : OrdinarySource := .rule 23 2796202 (.cyclic d4540 d4544 d3929 d4545 d4548 #[[1],[0,1]] #[[0,1],[0]])
theorem checked411 : source411.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source412 : OrdinarySource := .rule 63 3074457345618258602 (.cyclic d4552 d4556 d4557 d4558 d4560 #[[5],[0,1,5],[2],[0,3,5],[0,5],[4]] #[[0,4],[1,4],[2],[3,4],[5],[0]])
theorem checked412 : source412.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source413 : OrdinarySource := .rule 63 3074457345618258602 (.cyclic d4563 d4566 d4567 d4568 d4570 #[[1],[0,1]] #[[0,1],[0]])
theorem checked413 : source413.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source414 : OrdinarySource := .rule 63 3074457345618258602 (.cyclic d4574 d4578 d4567 d3626 d3622 #[[1],[0,1]] #[[0,1],[0]])
theorem checked414 : source414.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
