import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! The finite-dimensional potential and its scalar dual multiplier. -/

namespace SpencerDiscrepancy.Dual

open Set Finset

noncomputable section

variable {I : Type*} [Fintype I]

def simplex (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

theorem simplex_nonempty [Nonempty I] : (simplex I).Nonempty := by
  classical
  let i := Classical.arbitrary I
  exact ⟨fun j ↦ if j = i then 1 else 0, fun j ↦ by dsimp only; split <;> norm_num, by simp⟩

theorem simplex_compact : IsCompact (simplex I) := by
  have he : simplex I = (⋂ i, {p : I → ℝ | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} := by
    ext; simp [simplex]
  have hc : IsClosed (simplex I) := by
    rw [he]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  apply IsCompact.of_isClosed_subset (s := Set.Icc (0 : I → ℝ) 1) isCompact_Icc hc
  intro p hp
  exact ⟨hp.1, fun i ↦ (single_le_sum (fun j _ ↦ hp.1 j) (mem_univ i)).trans_eq hp.2⟩

def primal (f : ℝ → ℝ) (y : I → ℝ) (d : ℝ) (p : I → ℝ) : ℝ :=
  ∑ i, (p i*y i + f (d*p i)/Real.sqrt d)

def potential (f : ℝ → ℝ) (y : I → ℝ) (d : ℝ) : ℝ := sSup (primal f y d '' simplex I)

def dualValue (g : ℝ → ℝ) (y : I → ℝ) (d lam : ℝ) : ℝ :=
  lam + ∑ i, g ((lam-y i)/Real.sqrt d) / Real.sqrt d

theorem continuous_potential (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun x : (I → ℝ) × Ioi (0 : ℝ) ↦ potential f x.1 x.2) := by
  unfold potential
  apply (simplex_compact (I := I)).continuous_sSup
    (f := fun (x : (I → ℝ) × Ioi (0 : ℝ)) p ↦ primal f x.1 x.2 p)
  change Continuous (fun x : ((I → ℝ) × Ioi (0 : ℝ)) × (I → ℝ) ↦ primal f x.1.1 x.1.2 x.2)
  unfold primal
  exact continuous_finsetSum _ (fun i _ ↦ by fun_prop (disch := intro x; exact (Real.sqrt_pos.mpr x.1.2.property).ne'))

private theorem centered (f : ℝ → ℝ) (y p : I → ℝ) {d : ℝ} (hd : 0 < d)
    (hp : p ∈ simplex I) (lam : ℝ) :
    primal f y d p = lam + ∑ i, (f (d*p i) - ((lam-y i)/Real.sqrt d)*(d*p i))/Real.sqrt d := by
  have hs := Real.sqrt_pos.mpr hd
  have hs2 := Real.sq_sqrt hd.le
  have hl : (∑ i, p i*lam) = lam := by rw [← sum_mul, hp.2, one_mul]
  conv_rhs => lhs; rw [← hl]
  rw [← sum_add_distrib]
  unfold primal
  apply sum_congr rfl
  intro i _
  field_simp
  linear_combination -(lam-y i)*p i*hs2

theorem weak_duality [Nonempty I] (f g : ℝ → ℝ) (y : I → ℝ) {d lam : ℝ} (hd : 0 < d)
    (hl : ∀ i, y i < lam)
    (hs : ∀ v z : ℝ, 0 < v → 0 ≤ z → f z-v*z ≤ g v) :
    potential f y d ≤ dualValue g y d lam := by
  apply csSup_le (simplex_nonempty.image _)
  rintro _ ⟨p,hp,rfl⟩
  rw [centered f y p hd hp lam]
  exact add_le_add le_rfl (sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right
    (hs _ _ (div_pos (sub_pos.mpr (hl i)) (Real.sqrt_pos.mpr hd)) (mul_nonneg hd.le (hp.1 i)))
    (Real.sqrt_nonneg _))

/-- The clamped sum of optimal masses hits the desired clock exactly. -/
theorem multiplier [Nonempty I] (Z : ℝ → ℝ) (y : I → ℝ) {d : ℝ} (hd : 0 < d)
    (hc : ContinuousOn Z (Ioi 0)) (hpos : ∀ x, 0 < x → 0 ≤ Z x)
    (hanti : AntitoneOn Z (Ioi 0))
    (honto : ∀ z, 0 < z → ∃ v, 0 < v ∧ Z v = z) :
    ∃ lam : ℝ, (∀ i, y i < lam) ∧ ∑ i, Z ((lam-y i)/Real.sqrt d) = d := by
  classical
  obtain ⟨i, _, hi⟩ := exists_max_image univ y univ_nonempty
  have hmax j := hi j (mem_univ _)
  let r := Real.sqrt d
  have hr : 0 < r := Real.sqrt_pos.mpr hd
  obtain ⟨a,ha,ha'⟩ := honto d hd
  obtain ⟨b,hb,hb'⟩ := honto (d/Fintype.card I) (by positivity)
  let L := y i + a*r
  let H := y i + max a b*r
  have hLH : L ≤ H := by dsimp [L,H]; gcongr; exact le_max_left _ _
  have hLy j : y j < L := (hmax j).trans_lt (by dsimp [L]; linarith [mul_pos ha hr])
  let mass (l : ℝ) := ∑ j, Z ((l-y j)/r)
  have hc' : ContinuousOn mass (Icc L H) := by
    apply continuousOn_finsetSum
    intro j _
    apply hc.comp (by fun_prop)
    intro l hl
    exact div_pos (sub_pos.mpr ((hLy j).trans_le hl.1)) hr
  have hL : d ≤ mass L := by
    have hz : (L-y i)/r=a := by dsimp [L]; field_simp; ring
    rw [← ha', ← hz]
    exact single_le_sum (f := fun j ↦ Z ((L-y j)/r))
      (fun j _ ↦ hpos _ (div_pos (sub_pos.mpr (hLy j)) hr)) (mem_univ i)
  have hH : mass H ≤ d := by
    have hcomp (j) : b ≤ (H-y j)/r := by
      rw [le_div_iff₀ hr]
      dsimp [H]
      linarith [mul_le_mul_of_nonneg_right (le_max_right a b) hr.le, hmax j]
    calc _ ≤ ∑ _ : I, d/Fintype.card I := sum_le_sum fun j _ ↦ (hanti hb
               (hb.trans_le (hcomp j)) (hcomp j)).trans_eq hb'
         _ = _ := by simp; field_simp
  obtain ⟨lam, hbound, heq⟩ := intermediate_value_Icc' hLH hc' ⟨hH,hL⟩
  exact ⟨lam, fun j ↦ (hLy j).trans_le hbound.1, heq⟩

theorem strong_duality [Nonempty I] (f g Z : ℝ → ℝ) (y : I → ℝ) {d lam : ℝ}
    (hd : 0 < d) (hl : ∀ i, y i < lam)
    (hs : ∀ v z : ℝ, 0 < v → 0 ≤ z → f z-v*z ≤ g v)
    (hz : ∀ v : ℝ, 0 < v → 0 ≤ Z v ∧ f (Z v)-v*Z v=g v)
    (hm : ∑ i, Z ((lam-y i)/Real.sqrt d) = d) :
    potential f y d = dualValue g y d lam := by
  let v (i : I) := (lam-y i)/Real.sqrt d
  let p i := Z (v i)/d
  have hv i : 0 < v i := div_pos (sub_pos.mpr (hl i)) (Real.sqrt_pos.mpr hd)
  have hp : p ∈ simplex I := ⟨fun i ↦ div_nonneg (hz _ (hv i)).1 hd.le, by
    dsimp [p,v]; rw [← sum_div, hm, div_self hd.ne']⟩
  have heq : primal f y d p = dualValue g y d lam := by
    rw [centered f y p hd hp lam]
    apply congrArg (lam + ·)
    apply sum_congr rfl
    intro i _
    change (f (d*(Z (v i)/d))-v i*(d*(Z (v i)/d)))/_ = _
    rw [show d*(Z (v i)/d) = Z (v i) by field_simp, (hz _ (hv i)).2]
  apply le_antisymm (weak_duality f g y hd hl hs)
  rw [← heq]
  apply le_csSup _ (mem_image_of_mem _ hp)
  use dualValue g y d lam
  rintro _ ⟨q,hq,rfl⟩
  rw [centered f y q hd hq lam]
  exact add_le_add le_rfl (sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right
    (hs _ _ (hv i) (mul_nonneg hd.le (hq.1 i))) (Real.sqrt_nonneg _))

end
end SpencerDiscrepancy.Dual
