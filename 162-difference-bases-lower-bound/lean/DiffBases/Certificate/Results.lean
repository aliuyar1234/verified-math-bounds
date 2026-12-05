import DiffBases.Certificate.Bounds
import DiffBases.Certificate.LineChecks
import DiffBases.Certificate.DiameterChecks1
import DiffBases.Certificate.DiameterChecks2
import DiffBases.Certificate.DiameterChecks3

namespace DiffBases.Certificate
set_option maxRecDepth 8192

def lineBranches : List (Inputs × Tree) :=
  [(line00,line00Tree), (line01,line01Tree), (line02,line02Tree), (line03,line03Tree),
   (line04,line04Tree), (line05,line05Tree), (line06,line06Tree), (line07,line07Tree),
   (line08,line08Tree), (line09,line09Tree), (line10,line10Tree), (line11,line11Tree),
   (line12,line12Tree), (line13,line13Tree), (line14,line14Tree), (line15,line15Tree),
   (line16,line16Tree), (line17,line17Tree), (line18,line18Tree), (line19,line19Tree),
   (line20,line20Tree), (line21,line21Tree), (line22,line22Tree), (line23,line23Tree),
   (line24,line24Tree), (line25,line25Tree), (line26,line26Tree), (line27,line27Tree),
   (line28,line28Tree), (line29,line29Tree), (line30,line30Tree), (line31,line31Tree),
   (line32,line32Tree), (line33,line33Tree), (line34,line34Tree), (line35,line35Tree),
   (line36,line36Tree), (line37,line37Tree), (line38,line38Tree), (line39,line39Tree),
   (line40,line40Tree), (line41,line41Tree), (line42,line42Tree), (line43,line43Tree),
   (line44,line44Tree), (line45,line45Tree), (line46,line46Tree), (line47,line47Tree),
   (line48,line48Tree), (line49,line49Tree)]

theorem line_cover_replay : lineBranches.all (fun c ↦ replay c.1 c.2) = true := by
  simp only [lineBranches,List.all_cons,List.all_nil,
    line00_checked, line01_checked, line02_checked, line03_checked, line04_checked,
    line05_checked, line06_checked, line07_checked, line08_checked, line09_checked,
    line10_checked, line11_checked, line12_checked, line13_checked, line14_checked,
    line15_checked, line16_checked, line17_checked, line18_checked, line19_checked,
    line20_checked, line21_checked, line22_checked, line23_checked, line24_checked,
    line25_checked, line26_checked, line27_checked, line28_checked, line29_checked,
    line30_checked, line31_checked, line32_checked, line33_checked, line34_checked,
    line35_checked, line36_checked, line37_checked, line38_checked, line39_checked,
    line40_checked, line41_checked, line42_checked, line43_checked, line44_checked,
    line45_checked, line46_checked, line47_checked, line48_checked, line49_checked, Bool.and_self]


def diameterBranches : List (Inputs × Tree) :=
  [(diameter00,diameter00Tree), (diameter01,diameter01Tree), (diameter02,diameter02Tree), (diameter03,diameter03Tree),
   (diameter04,diameter04Tree), (diameter05,diameter05Tree), (diameter06,diameter06Tree), (diameter07,diameter07Tree),
   (diameter08,diameter08Tree), (diameter09,diameter09Tree), (diameter10,diameter10Tree), (diameter11,diameter11Tree),
   (diameter12,diameter12Tree), (diameter13,diameter13Tree), (diameter14,diameter14Tree), (diameter15,diameter15Tree),
   (diameter16,diameter16Tree), (diameter17,diameter17Tree), (diameter18,diameter18Tree), (diameter19,diameter19Tree),
   (diameter20,diameter20Tree), (diameter21,diameter21Tree), (diameter22,diameter22Tree), (diameter23,diameter23Tree),
   (diameter24,diameter24Tree), (diameter25,diameter25Tree), (diameter26,diameter26Tree), (diameter27,diameter27Tree),
   (diameter28,diameter28Tree), (diameter29,diameter29Tree), (diameter30,diameter30Tree), (diameter31,diameter31Tree),
   (diameter32,diameter32Tree), (diameter33,diameter33Tree), (diameter34,diameter34Tree), (diameter35,diameter35Tree),
   (diameter36,diameter36Tree), (diameter37,diameter37Tree), (diameter38,diameter38Tree), (diameter39,diameter39Tree),
   (diameter40,diameter40Tree), (diameter41,diameter41Tree), (diameter42,diameter42Tree), (diameter43,diameter43Tree),
   (diameter44,diameter44Tree), (diameter45,diameter45Tree), (diameter46,diameter46Tree), (diameter47,diameter47Tree),
   (diameter48,diameter48Tree), (diameter49,diameter49Tree)]

theorem diameter_cover_replay : diameterBranches.all (fun c ↦ replay c.1 c.2) = true := by
  simp only [diameterBranches,List.all_cons,List.all_nil,
    diameter00_checked, diameter01_checked, diameter02_checked, diameter03_checked, diameter04_checked,
    diameter05_checked, diameter06_checked, diameter07_checked, diameter08_checked, diameter09_checked,
    diameter10_checked, diameter11_checked, diameter12_checked, diameter13_checked, diameter14_checked,
    diameter15_checked, diameter16_checked, diameter17_checked, diameter18_checked, diameter19_checked,
    diameter20_checked, diameter21_checked, diameter22_checked, diameter23_checked, diameter24_checked,
    diameter25_checked, diameter26_checked, diameter27_checked, diameter28_checked, diameter29_checked,
    diameter30_checked, diameter31_checked, diameter32_checked, diameter33_checked, diameter34_checked,
    diameter35_checked, diameter36_checked, diameter37_checked, diameter38_checked, diameter39_checked,
    diameter40_checked, diameter41_checked, diameter42_checked, diameter43_checked, diameter44_checked,
    diameter45_checked, diameter46_checked, diameter47_checked, diameter48_checked, diameter49_checked, Bool.and_self]

/-- The expected cost, radius, first-mode branch and directed rounding
are checked separately from the traversal of a subdivision. -/
def metadata (num den radius factor deficitNum : Int) (j : Nat) (i : Inputs) : Bool :=
  let dDen : Int := 125000000000000000
  let idx : Int := j
  let expectedD := -((-(deficitNum*(2500-idx*idx)*unit))/(dDen*2500))
  i.factor == factor && i.radius == radius && i.angle == 449340945790900 &&
    i.mass == -((-den*unit)/num) && i.residual == (num-2*den)*unit/num &&
    i.target == ((num-2*den)*3*unit+4*den*radius)/(3*num) &&
    i.deficit == expectedD && i.seedLow == i.target-divUp i.deficit (dist i radius) &&
    i.curvature == 3509148623108410 && i.extraCurve == 4136821135643092

theorem line_metadata : lineBranches.length = 50 ∧
    (lineBranches.zipIdx.all fun ⟨c,j⟩ ↦
      metadata 9737931 4000000 1100000000000 2 795527230409 j c.1) = true := by decide +kernel

theorem diameter_metadata : diameterBranches.length = 50 ∧
    (diameterBranches.zipIdx.all fun ⟨c,j⟩ ↦
      metadata 24347 10000 3900000000000 1 11949294500179 j c.1) = true := by decide +kernel

theorem line_guards : (lineBranches.all fun c ↦ guards c.1) = true := by decide +kernel

theorem diameter_guards : (diameterBranches.all fun c ↦ guards c.1) = true := by decide +kernel

private def Tree.stats : Tree → Nat × Nat × Nat
  | .leaf .empty => (0,0,1)
  | .leaf _ => (0,1,0)
  | .fork a b =>
    let x := a.stats
    let y := b.stats
    (1+x.1+y.1, x.2.1+y.2.1, x.2.2+y.2.2)

private def shape (bs : List (Inputs × Tree)) : Nat × Nat × Nat :=
  bs.foldl (fun x c ↦
    let y := c.2.stats
    (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)) (0,0,0)

theorem line_tree_counts : shape lineBranches = (1054,1100,4) := by decide +kernel

theorem diameter_tree_counts : shape diameterBranches = (2997,3047,0) := by decide +kernel

end DiffBases.Certificate
