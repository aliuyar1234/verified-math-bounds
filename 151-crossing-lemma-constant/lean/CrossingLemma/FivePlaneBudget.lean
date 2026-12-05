import CrossingLemma.Discharging
import CrossingLemma.DiskModel

namespace CrossingLemma

namespace FivePlane

def side (a w η : Q) := a-w-2*η
def hBlock (a η : Q) (d j : Nat) : Q := 8+(if d = 12 then 48 else 12)*η-(6+2*(d : Q)-j)*a
def generic (a w η : Q) := 1+η-2*a-4*side a w η
def weak (a w η : Q) := generic a w η+side a w η
def multi (a w η : Q) := weak a w η+side a w η
def strong (a w η : Q) := multi a w η+side a w η
def full (a : Q) := (2-3*a)/3
def pentagon (w η : Q) := 1+5*η-5*w
def singleShared (a w η : Q) := hBlock a η 12 1+strong a w η
def mixedThree (a w η : Q) := hBlock a η 12 0+2*weak a w η+multi a w η

/-- R2 local lower budgets in the same order as the verifier, including both
comparisons for each long-face donor and each quadrilateral donor. -/
def faceRows (refined : Bool) (a w η : Q) : List Q := Id.run do
  let s := side a w η
  let g := generic a w η
  let u := weak a w η
  let v := multi a w η
  let z := strong a w η
  let J := full a
  let H := hBlock a η
  let V := 1-η-a
  let sides := [V+w, 2*V+4*η-3*w, (3*V+4*η-2*w)/2, (4*V+4*η-w)/3, 1-a]
  let common := [a,η,w,s,w-2*s,V,pentagon w η,1+η-w,2*η+w+s-a,g,2-3*a,4*η,
    1+3*η-2*w-2*s-a,2*V+4*η-4*w,1-a-J,J-z,z-v,v-u,u-g,J-g,g,H 10 0,H 11 1,
    H 12 3,H 11 0+g,H 12 2+g,H 12 0+2*a+g,H 12 0+1-a]
  let donors := sides.flatMap fun value => [H 12 0+value,value-g]
  let fixed := [H 12 0+2*z,singleShared a w η,H 12 0+4*u,H 12 1+3*u]
  let special := if refined then [H 12 0+3*u+2*s,H 12 0+3*u+2*s,H 12 1+2*u+2*s]
    else [H 12 1+2*u,mixedThree a w η,H 12 0+2*u+J,H 12 0+3*z]
  return common++donors++fixed++special

def feasible (r : Bool) (a w η : Q) := (faceRows r a w η).all (fun x => decide (0 ≤ x)) = true

theorem coarse_rows : feasible false (63/220) (1/5) 0 := by unfold feasible; decide +kernel
theorem refined_rows : feasible true (23/80) (1/5) 0 := by unfold feasible; decide +kernel
theorem weighted_rows : feasible true (23/80+13/8*(1/2000)) (1/5+1/2000) (1/2000) := by unfold feasible; decide +kernel

theorem row_counts : (faceRows false 0 0 0).length = 46 ∧ (faceRows true 0 0 0).length = 45 := by decide +kernel

theorem coarse_dual (a w : Q) : (mixedThree a w 0+8/5*pentagon w 0)/44 = 63/220-a := by
  unfold mixedThree hBlock multi weak generic side pentagon; simp; grind

theorem refined_dual (a w η : Q) :
    (singleShared a w η+pentagon w η/5)/32 = 23/80+13/8*η-a := by
  unfold singleShared hBlock strong multi weak generic side pentagon; simp; grind

theorem coarse_optimal {a w : Q} (h : 0 ≤ mixedThree a w 0) (v : 0 ≤ pentagon w 0) : a ≤ 63/220 := by
  have := coarse_dual a w; grind

theorem refined_optimal {a w η : Q} (h : 0 ≤ singleShared a w η) (v : 0 ≤ pentagon w η) :
    a ≤ 23/80+13/8*η := by have := refined_dual a w η; grind

/-- Physical configurations whose terminal estimates do not use slot enumeration. -/
inductive StandardCase (refined : Bool) where
  | triangleOne | triangleTwo | triangleThree | quadZero | quadOne | quadMany
  | hTen | hElevenShared | hTwelveShared | hElevenQ | hTwelveQ | artificial | holeDonor
  | longDonor | quadDonorOne | quadDonorTwo | quadDonorThree | quadDonorFour
  | twoStrong | fourWeak | sharedStrong | threeWeakShared
  | coarseShared : refined = false → StandardCase refined
  | coarseMixed : refined = false → StandardCase refined
  | coarseFull : refined = false → StandardCase refined
  | coarseSingleton : refined = false → StandardCase refined

def StandardCase.budget (a w η : Q) : StandardCase r → Q
  | .triangleOne => 2*η+w+side a w η-a
  | .triangleTwo => generic a w η
  | .triangleThree => 2-3*a
  | .quadZero => 4*η
  | .quadOne => 1+3*η-2*w-2*side a w η-a
  | .quadMany => 2*(1-η-a)+4*η-4*w
  | .hTen => hBlock a η 10 0
  | .hElevenShared => hBlock a η 11 1
  | .hTwelveShared => hBlock a η 12 3
  | .hElevenQ => hBlock a η 11 0+generic a w η
  | .hTwelveQ => hBlock a η 12 2+generic a w η
  | .artificial => hBlock a η 12 0+2*a+generic a w η
  | .holeDonor => hBlock a η 12 0+1-a
  | .longDonor => hBlock a η 12 0+(1-η-a+w)
  | .quadDonorOne => hBlock a η 12 0+(2*(1-η-a)+4*η-3*w)
  | .quadDonorTwo => hBlock a η 12 0+(3*(1-η-a)+4*η-2*w)/2
  | .quadDonorThree => hBlock a η 12 0+(4*(1-η-a)+4*η-w)/3
  | .quadDonorFour => hBlock a η 12 0+(1-a)
  | .twoStrong => hBlock a η 12 0+2*strong a w η
  | .fourWeak => hBlock a η 12 0+4*weak a w η
  | .sharedStrong => singleShared a w η
  | .threeWeakShared => hBlock a η 12 1+3*weak a w η
  | .coarseShared _ => hBlock a η 12 1+2*weak a w η
  | .coarseMixed _ => mixedThree a w η
  | .coarseFull _ => hBlock a η 12 0+2*weak a w η+full a
  | .coarseSingleton _ => hBlock a η 12 0+3*strong a w η

theorem standard_budget_mem (tag : StandardCase r) (a w η : Q) :
    tag.budget a w η ∈ faceRows r a w η := by
  cases tag <;> simp_all [StandardCase.budget,faceRows]

/-- Input for a Q face or an H face already classified by the cited
incidence/wedge rules. A saturated H can instead present its actual slot
multiplicities and the two charging-side implications used by the transfer rule. -/
inductive LocalAccount (r : Bool) (a w η balance : Q) : Prop where
  | classified (tag : StandardCase r) (budget : tag.budget a w η ≤ balance)
  | largeQ (x y : Nat) (long : 5 ≤ y) (ordinary : (x : Q)*(1-η-a)+(y : Q)*(1+η-w)-4 ≤ balance)
  | holesQ (x y : Nat) (withBoundary : (x : Q)*(1-η-a)+(y : Q)*(1+η-w) ≤ balance)
  | saturated (x y z : Disk.Group) (shared : Bool) (refined : r = true)
      (selection : Disk.Selection shared x y z) (capacity : Disk.capacity x y z)
      (physical paidScore : Nat)
      (portSides : Disk.ports x y z ≤ physical)
      (scoreReceipts : Disk.score x y z ≤ paidScore)
      (twoReal : shared = false → physical = 2 → 4 ≤ paidScore)
      (receipts : hBlock a η 12 (if shared then 1 else 0)+
        (physical : Q)*weak a w η+(paidScore : Q)*side a w η ≤ balance)

def DiskGuarantee := ∀ {sh x y z}, Disk.Selection sh x y z → Disk.capacity x y z →
  (if sh then 1 else 2) ≤ Disk.ports x y z ∧
    (Disk.ports x y z ≤ (if sh then 2 else 3) → 2 ≤ Disk.score x y z)

theorem local_nonneg {r a w η balance} (disk : r = true → DiskGuarantee) (rows : feasible r a w η) (f : LocalAccount r a w η balance) :
    0 ≤ balance := by
  have useRow (x : Q) (hx : x ∈ faceRows r a w η) : 0 ≤ x := of_decide_eq_true (List.all_eq_true.mp rows x hx)
  cases f with
  | classified tag budget => exact Rat.le_trans (useRow _ (standard_budget_mem tag a w η)) budget
  | largeQ x y long bound =>
    have pa := useRow (1-η-a) (by cases r <;> simp [faceRows])
    have pw := useRow (1+η-w) (by cases r <;> simp [faceRows])
    have pent := useRow (pentagon w η) (by cases r <;> simp [faceRows])
    have xx := Rat.mul_nonneg (show (0 : Q) ≤ x by exact_mod_cast Nat.zero_le x) pa
    have yy := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr long) pw
    unfold pentagon at pent; grind
  | holesQ x y bound =>
    have pa := useRow (1-η-a) (by cases r <;> simp [faceRows])
    have pw := useRow (1+η-w) (by cases r <;> simp [faceRows])
    have xx := Rat.mul_nonneg (show (0 : Q) ≤ x by exact_mod_cast Nat.zero_le x) pa
    have yy := Rat.mul_nonneg (show (0 : Q) ≤ y by exact_mod_cast Nat.zero_le y) pw
    grind
  | saturated x y z sh refined sel cap physical paid ports paidFor twoReal receipts =>
    subst r
    obtain ⟨floor,short⟩ := disk rfl sel cap
    have sn := useRow (side a w η) (by simp [faceRows])
    have gn := useRow (generic a w η) (by simp [faceRows])
    have un : 0 ≤ weak a w η := by unfold weak; grind
    have dominate (k b : Nat) (pk : k ≤ physical) (pb : b ≤ paid) :
        (k : Q)*weak a w η+(b : Q)*side a w η ≤ (physical : Q)*weak a w η+(paid : Q)*side a w η := by
      have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr pk) un
      have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr pb) sn
      grind
    cases sh with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at floor short receipts
      by_cases many : 4 ≤ physical
      · have row := useRow (hBlock a η 12 0+4*weak a w η) (by simp [faceRows])
        have := dominate 4 0 many (Nat.zero_le _); grind
      · have scores := short (by omega)
        by_cases justTwo : physical = 2
        · have row := useRow (hBlock a η 12 0+2*strong a w η) (by simp [faceRows])
          have := dominate 2 4 (by omega) (twoReal rfl justTwo); unfold strong multi at row; grind
        · have row := useRow (hBlock a η 12 0+3*weak a w η+2*side a w η) (by simp [faceRows])
          have := dominate 3 2 (by omega) (by omega); grind
    | true =>
      simp only [ite_true] at floor short receipts
      by_cases many : 3 ≤ physical
      · have row := useRow (hBlock a η 12 1+3*weak a w η) (by simp [faceRows])
        have := dominate 3 0 many (Nat.zero_le _); grind
      · have scores := short (by omega)
        by_cases justOne : physical = 1
        · have row := useRow (singleShared a w η) (by simp [faceRows])
          have := dominate 1 2 (by omega) (by omega); unfold singleShared strong multi at row; grind
        · have row := useRow (hBlock a η 12 1+2*weak a w η+2*side a w η) (by simp [faceRows])
          have := dominate 2 2 (by omega) (by omega); grind

/-- A face-by-face allocation on the modified drawing. The charge bound
accounts for surviving crossings and distinct lost pivot crossings. -/
structure Account where
  initial : Int
  crossingCorners : Nat
  edgeIncidences : Int

def credit (η a : Q) (f : Account) : Q := f.initial+η*f.crossingCorners-a*f.edgeIncidences

/-- Raw incidence totals of the BFKP modified drawing. Payment i→j is
credited once to j and debited once to i by the definition of net. -/
structure BFKPHBlockHypothesis (r : Bool) (a w η n m X : Q) where
  faces : List Nat
  account : Nat → Account
  transfer : Nat → Nat → Q
  baseTotal : total faces (fun i => ((account i).initial : Q)) = 4*(n-2)
  crossingTotal : total faces (fun i => ((account i).crossingCorners : Q)) ≤ 4*X
  incidenceTotal : total faces (fun i => ((account i).edgeIncidences : Q)) = 2*m
  faceData : ∀ i ∈ faces, LocalAccount r a w η
    (credit η a (account i)+total faces (fun j => transfer j i)-total faces (transfer i))

theorem sum_accounts {r a w η n m X} (disk : r = true → DiskGuarantee) (D : BFKPHBlockHypothesis r a w η n m X)
    (rows : feasible r a w η) : 2*a*m ≤ 4*(n-2)+4*η*X := by
  have pn : 0 ≤ η := of_decide_eq_true (List.all_eq_true.mp rows η (by cases r <;> simp [faceRows]))
  have h := total_nonneg D.faces (fun i hi => local_nonneg disk rows (D.faceData i hi))
  have sum (ls : List Nat) : total ls (fun i => credit η a (D.account i)+
        total D.faces (fun j => D.transfer j i)-total D.faces (D.transfer i)) =
      total ls (fun i => ((D.account i).initial : Q))+
      η*total ls (fun i => ((D.account i).crossingCorners : Q))-
      a*total ls (fun i => ((D.account i).edgeIncidences : Q))+
      total ls (fun i => total D.faces (fun j => D.transfer j i))-total ls (fun i => total D.faces (D.transfer i)) := by
    induction ls with
    | nil => simp; grind
    | cons i ls ih => simp only [total_cons]; rw [ih]; unfold credit; grind
  have cancels := total_swap D.faces D.faces D.transfer
  have corners := Rat.mul_le_mul_of_nonneg_left D.crossingTotal pn
  rw [sum,D.baseTotal,D.incidenceTotal] at h; grind

end FivePlane
end CrossingLemma
