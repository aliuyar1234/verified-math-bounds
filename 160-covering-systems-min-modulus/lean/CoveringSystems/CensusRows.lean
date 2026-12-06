import CoveringSystems.CensusMatrix
import CoveringSystems.CensusSchedule

namespace CoveringSystems.Census.Summary
open DivisorModel Rough HeightAtoms

def rangeOK (f : Nat → Bool) (start n : Nat) := (List.range' start n).all f

theorem join {f l i j} (a : rangeOK f l i=true) (b : rangeOK f (l+i) j=true) : rangeOK f l (i+j)=true := by
  unfold rangeOK at *; rw [← List.range'_append_1,List.all_append,a,b]; rfl

theorem each {f n} (all : rangeOK f 0 n=true) (i : Nat) (hi : i<n) : f i=true :=
  List.all_eq_true.mp all _ (List.mem_range'_1.mpr ⟨Nat.zero_le _,by omega⟩)

def transitions (p a q n K : Nat) (w : Weights) (old next : Row) (routes : Nat → Route) (i : Nat) :=
  stepCheck p a q n K w next (old.point i) (routes i) (old.value i)

theorem row_step {p a q cap m n K : Nat} {b : PrimeStage} {bs : List PrimeStage} {w : Weights} {r old : Row}
    {routes : Nat → Route} (hp : 1<p) (pb : b.prime=q) (ab : b.δ=(cap:Rat)/10000)
    (j : 13224/p/q≤m) (j2 : 13224/p^2/q≤m) (shrink : n≤m) (depth : K≤b.depth+1)
    (weights : w.check q cap K=true) (next : Valid p a n bs r)
    (table : rangeOK (transitions p a q n K w old r routes) 0 old.size=true) :
    Valid p a m (b::bs) old := by
  intro i hi ds h
  subst q
  exact step_valid hp j j2 shrink depth (w.checked rfl ab weights) next h (routes i) (old.value i) (each table i hi)

def terminalCheck (p a : Nat) (r : Row) (i : Nat) := decide (normLoss p a (r.point i)≤r.value i)

theorem row_last {p a m : Nat} (hp : 1<p) (r : Row) (check : rangeOK (terminalCheck p a r) 0 r.size=true) :
    Valid p a m [] r := terminal_valid hp r (fun i hi => of_decide_eq_true (each check i hi))

def originCheck (p m : Nat) (x : Point) :=
  decide (x.height=1 ∧ x.first=upTo [1] (13224/p) ∧ x.second=upTo [1] (13224/p^2)) &&
    (List.range (m+1)).all (fun t => x.count t==upTo [1] t)

theorem row_payment {p a m i amount : Nat} {sample : List PrimeStage} {r : Row}
    (hp : 1<p) (cap : a≤5000) (eq : R4.finiteStages (p-1) 0=sample) (index : i<r.size)
    (origin : originCheck p m (r.point i)=true)
    (quoted : (amount:Rat)≤afterLoss sample p a ((r.value i:Rat)/(unit:Rat)))
    {H : Nat} (depth : 60≤H) (valid : Valid p a m (sample.map (Early.resetDepth H)) r) :
    (amount:Rat)≤StrikeGrid.credit (R4.finiteStages (p-1) H) p a*(StrikeGrid.scale:Rat) := by
  let pre := sample.map (Early.resetDepth H)
  have he : R4.finiteStages (p-1) H=pre := (finite_reset ..).trans (congrArg (List.map _) eq)
  have stages (b : PrimeStage) (hb : b∈pre) : 15≤b.depth := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb; change 15≤H; omega
  obtain ⟨num,small⟩ := Bool.and_eq_true_iff.mp origin
  obtain ⟨height,first,second⟩ := of_decide_eq_true num
  have B := valid i index [1] ⟨height,first,second,fun t ht =>
    beq_iff_eq.mp (List.all_eq_true.mp small t (List.mem_range.mpr (by omega)))⟩
  simp only [Rat.natCast_mul,expectation_scale] at B
  have corr : expectation pre (fun xs => (loss p a xs:Rat)) [1]≤(r.value i:Rat)/(unit:Rat) := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (by decide : 0<unit))
    rw [Rat.div_mul_cancel (by decide : (unit:Rat)≠0)]; exact B
  have payment := credit_afterLoss pre hp cap stages _ corr
  unfold afterLoss pre at payment
  rw [Early.fold_reset] at payment
  rw [he]; exact Rat.le_trans quoted payment

end CoveringSystems.Census.Summary
