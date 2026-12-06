import CoveringSystems.SavingQuote

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel PrimeStage Census.Summary BandSieve HeightAtoms HeightAtoms.Middle

def subtotal (g : Geometry) (wt price : Nat → Nat) :=
  ((List.range g.size).map (fun i => (wt i/g.height i)*price (g.height i))).sum/FixedLaw.scale

private theorem castSum (xs : List Nat) (f : Nat → Nat) :
    (((xs.map f).sum:Nat):Rat)=(xs.map (fun x => (f x:Rat))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]

theorem subtotal_bound (bs : List PrimeStage) (g : Geometry) (wt price : Nat → Nat)
    (valid : Good g wt bs) (positive : ∀ i,i<g.size → 0<g.height i) (unique : ((List.range g.size).map g.height).Nodup) :
    (subtotal g wt price:Rat)≤value bs (fun x => (price x:Rat)) := by
  let gain (h : Nat) := (price h:Rat)
  have atom (i : Nat) (hi : i∈List.range g.size) : (((wt i/g.height i)*price (g.height i):Nat):Rat)≤
      (FixedLaw.scale:Rat)*(probability bs (g.height i)*gain (g.height i)) := by
    have H := valid i (List.mem_range.mp hi)
    have L := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self (wt i) (g.height i))
    rw [Rat.natCast_mul] at L
    have ord : ((wt i/g.height i:Nat):Rat)≤(FixedLaw.scale:Rat)*probability bs (g.height i) := by
      apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (positive i (List.mem_range.mp hi))); grind only
    have pay := Rat.mul_le_mul_of_nonneg_right ord (Rat.natCast_nonneg (a:=price (g.height i)))
    rw [Rat.natCast_mul]; dsimp only [gain]; grind only
  have M := FixedLaw.sum_bound atom; rw [FixedLaw.sum_scale] at M
  have S := subset_sum bs ((List.range g.size).map g.height) unique gain (fun _ => Rat.natCast_nonneg)
  simp only [List.map_map,Function.comp_def] at S
  have total := Rat.le_trans M (Rat.mul_le_mul_of_nonneg_left S (Rat.natCast_nonneg (a:=FixedLaw.scale)))
  unfold subtotal; apply FixedLaw.floor_bound (by decide); rw [castSum]; change _ ≤ value bs gain*_
  rw [Rat.mul_comm (value bs gain)]; exact total

theorem at_stage (base : List Nat) (pos : ∀ d∈base,0<d) (pre : List PrimeStage) (wide : ∀ x∈pre,29≤x.prime)
    (g : Geometry) (wt : Nat → Nat) (valid : Good g wt pre) (positive : ∀ i,i<g.size → 0<g.height i)
    (unique : ((List.range g.size).map g.height).Nodup) (b : PrimeStage) {a : Nat} (rough : 29≤b.prime)
    (cap : a≤5000) (rate : b.δ=(a:Rat)/10000) (depth : 60≤b.depth) (r k limit : Nat) (rp : 0<r) :
    (subtotal g wt (model (upTo base) b.prime a base.length r k limit):Rat)≤
      (W:Rat)*expectation pre (localLayered (stencil (r:Rat)⁻¹ k limit) r b) base := by
  let m:=model (upTo base) b.prime a base.length r k limit
  let u:=localLayered (stencil (r:Rat)⁻¹ k limit) r b
  have I := integrate_path pre wide (fun h => (m h:Rat)) (fun ds => u ds*(W:Rat)) (base:=base) (by
    intro w hits ds path; rw [Rat.mul_comm]; exact model_sound path pos b rough cap rate depth r k limit rp)
  rw [expectation_scale,Rat.mul_comm] at I
  exact Rat.le_trans (subtotal_bound pre g wt m valid positive unique) I

/-- Prefix totals are in units of 2⁴⁴. -/
def Budget (r k limit hi H amount : Nat) (base : List Nat) :=
  (amount:Rat)≤(W:Rat)*Layered (stencil (r:Rat)⁻¹ k limit) r (R4.between 28 hi H) base

theorem budget_origin (r k limit H : Nat) (base : List Nat) : Budget r k limit 28 H 0 base := by
  unfold Budget; rw [Census.Summary.block_origin]
  have z : Layered (stencil (r:Rat)⁻¹ k limit) r [] base=0 := by
    unfold Layered layers; have eq := mass_mul_right (stencil (r:Rat)⁻¹ k limit) (fun _ => 1) 0
    simp only [Rat.mul_zero] at eq; simpa only [delta,scalarCost,Rat.sub_self] using eq
  rw [z,Rat.mul_zero]; exact Rat.le_refl

theorem budget_step {r k limit lo hi q a H earlier quote : Nat} (base : List Nat) (pos : ∀ d∈base,0<d)
    (rp : 0<r) (low : 28≤lo) (order : lo≤hi) (high : hi≤100003) (depth : 60≤H)
    (single : Middle.keys lo hi=[(q,a)]) (cap : a≤5000) (g : Geometry) (wt : Nat → Nat)
    (law : Good g wt (R4.between 28 lo H)) (positive : ∀ i,i<g.size → 0<g.height i)
    (unique : ((List.range g.size).map g.height).Nodup)
    (payment : quote≤subtotal g wt (model (upTo base) q a base.length r k limit))
    (before : Budget r k limit lo H earlier base) : Budget r k limit hi H (earlier+quote) base := by
  let pre := R4.between 28 lo H
  have wide (x : PrimeStage) (hx : x∈pre) : 29≤x.prime := by
    obtain ⟨p,h,he⟩ := List.mem_filterMap.mp hx
    have low := (List.mem_range'_1.mp h).1; rw [(R4.entry_info he).1]; omega
  have align := (Middle.actual_keys (lo:=lo) high H).trans single
  have one {xs : List PrimeStage} (h : xs.map StrikeGrid.schedulePair=[(q,a)]) : ∃ b,xs=[b] ∧ b.prime=q ∧ (R4.caps b.prime).val=a := by
    cases xs with
    | nil => simp at h
    | cons b bs =>
      obtain ⟨pair,endp⟩ := List.cons.inj h
      have empty := List.map_eq_nil_iff.mp endp
      exact ⟨b,by simp [empty],(Prod.mk.inj pair).1,(Prod.mk.inj pair).2⟩
  obtain ⟨b,span,pEq,aEq⟩ := one align
  have mem : b∈R4.between lo hi H := by rw [span]; simp
  obtain ⟨p,member,he⟩ := List.mem_filterMap.mp mem
  obtain ⟨pkey,_,rate⟩ := R4.entry_info he
  have lowerBound := (List.mem_range'_1.mp member).1
  have bd : b.depth=H := by unfold Schedule.entry at he; split at he <;> cases he; rfl
  have R : b.δ=(a:Rat)/10000 := by simpa only [← pkey,aEq] using rate
  have cost := at_stage base pos pre wide g wt law positive unique b (by omega) cap R (by omega) r k limit rp
  rw [pEq] at cost
  have price := Rat.le_trans (Rat.natCast_le_natCast.mpr payment) cost
  unfold Budget at before ⊢
  rw [StrikeGrid.between_append low order H,span,layered_append,show Layered (stencil (r:Rat)⁻¹ k limit) r [b]=localLayered (stencil (r:Rat)⁻¹ k limit) r b from funext (single_layered _ _ b),Rat.mul_add,Rat.natCast_add]
  dsimp only [pre] at price; grind only

end CoveringSystems.SavingLedger.RoughStage
