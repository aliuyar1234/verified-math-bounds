import SpencerDiscrepancy.PairedDirection

/-! Free cube coordinates, feasible perturbations, and the dimension available after row constraints. -/

namespace SpencerDiscrepancy.Face

open Finset Filter Topology Set Module
open scoped RealInnerProductSpace

noncomputable section

variable {n : ℕ}

def dot (a x : Fin n → ℝ) : ℝ := ∑ j, a j*x j
def energy (x : Fin n → ℝ) : ℝ := ∑ j, x j^2
def cube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ j, |x j| ≤ 1}
def free (x : Fin n → ℝ) := Finset.univ.filter (fun j ↦ |x j| < 1)
def move (x u : Fin n → ℝ) (t : ℝ) := fun j ↦ x j+t*u j

theorem cube_compact (n : ℕ) : IsCompact (cube n) := by
  have he : cube n = Icc (-1 : Fin n → ℝ) 1 := by
    ext x; constructor
    · exact fun h ↦ ⟨fun j ↦ (abs_le.mp (h j)).1,fun j ↦ (abs_le.mp (h j)).2⟩
    · exact fun h j ↦ abs_le.mpr ⟨h.1 j,h.2 j⟩
  rw [he]; exact isCompact_Icc

theorem energy_continuous : Continuous (@energy n) := by unfold energy; fun_prop

theorem dot_continuous (a : Fin n → ℝ) : Continuous (dot a) := by unfold dot; fun_prop

theorem residual_le_free {x : Fin n → ℝ} (hx : x ∈ cube n) :
    (n:ℝ)-energy x ≤ (free x).card := by
  calc _ = ∑ j, (1-x j^2) := by simp [energy,sum_sub_distrib]
       _ ≤ ∑ j, (if j ∈ free x then (1:ℝ) else 0) := by
         apply sum_le_sum
         intro j _
         by_cases h : j ∈ free x
         · simp [h,sq_nonneg]
         · have he : |x j| = 1 := (hx j).antisymm (by simpa [free] using h)
           have hsq := congrArg (·^2) he
           simp only [sq_abs,one_pow] at hsq
           simp [h,hsq]
       _ = _ := by simp

theorem energy_le {x : Fin n → ℝ} (hx : x ∈ cube n) : energy x ≤ n := by
  calc _ ≤ ∑ _ : Fin n, (1:ℝ) := sum_le_sum fun j _ ↦ by
         have hh := pow_le_pow_left₀ (abs_nonneg _) (hx j) 2
         simpa using hh
       _ = _ := by simp

theorem energy_move (x u : Fin n → ℝ) (t : ℝ) :
    energy (move x u t) = energy x + 2*t*(dot x u) + t^2*energy u := by
  simp only [energy,move,dot,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

theorem dot_move (a x u : Fin n → ℝ) (t : ℝ) :
    dot a (move x u t) = dot a x+t*dot a u := by
  simp only [dot,move,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

def restrictTo (J : Finset (Fin n)) (x : Fin n → ℝ) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 (fun j : J ↦ x j)

def extend (J : Finset (Fin n)) (v : EuclideanSpace ℝ J) : Fin n → ℝ :=
  fun j ↦ if h : j ∈ J then v ⟨j,h⟩ else 0

theorem dot_extend (a : Fin n → ℝ) (J : Finset (Fin n)) (v : EuclideanSpace ℝ J) :
    dot a (extend J v) = ⟪restrictTo J a,v⟫ := by
  classical
  calc _ = ∑ j ∈ J, a j * extend J v j := by
           exact (sum_subset (subset_univ J) (fun j _ hj ↦ by simp [extend,hj])).symm
       _ = ∑ j : J, a j * v j := by
           rw [← sum_attach J]
           apply sum_congr rfl
           intro j _
           simp [extend,j.property]
       _ = _ := by simp [PiLp.inner_apply,restrictTo,mul_comm]

theorem energy_extend (J : Finset (Fin n)) (v : EuclideanSpace ℝ J) :
    energy (extend J v) = ‖v‖^2 := by
  calc _ = dot (extend J v) (extend J v) := by simp [dot,energy,pow_two]
       _ = _ := by
         rw [dot_extend,← real_inner_self_eq_norm_sq]
         congr 1
         ext j
         simp [restrictTo,extend]

theorem restrict_norm {a : Fin n → ℝ} (ha : ∀ j, |a j| ≤ 1) (J : Finset (Fin n)) :
    ‖restrictTo J a‖^2 ≤ J.card := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc _ ≤ ∑ _ : J, (1:ℝ) := sum_le_sum fun j _ ↦ by
         simpa [restrictTo] using pow_le_pow_left₀ (abs_nonneg _) (ha j) 2
       _ = _ := by simp

theorem locally_feasible {x : Fin n → ℝ} (hx : x ∈ cube n) (v : EuclideanSpace ℝ (free x)) :
    ∀ᶠ t : ℝ in 𝓝 0, move x (extend (free x) v) t ∈ cube n := by
  apply Filter.eventually_all.mpr
  intro j
  by_cases h : j ∈ free x
  · have hh : |x j| < 1 := (mem_filter.mp h).2
    have H : ∀ᶠ t : ℝ in 𝓝 0, |x j+t*extend (free x) v j| < 1 := (isOpen_lt (by fun_prop : Continuous (fun t : ℝ ↦ |x j+t*extend (free x) v j|))
      continuous_const).mem_nhds (x := 0) (by simpa using hh)
    exact H.mono fun _ h' ↦ le_of_lt h'
  · filter_upwards with t
    simpa [move,extend,h] using hx j

/-- All vectors in the kernel are perpendicular to the current point and the chosen rows. -/
def constraints (J : Finset (Fin n)) (x : Fin n → ℝ)
    (A : Fin n → Fin n → ℝ) (H : Finset (Fin n)) :
    EuclideanSpace ℝ J →ₗ[ℝ] (Option H → ℝ) :=
  LinearMap.pi fun i ↦ innerₛₗ ℝ (restrictTo J (i.elim x (fun j ↦ A j)))

theorem dimension (J : Finset (Fin n)) (x : Fin n → ℝ)
    (A : Fin n → Fin n → ℝ) (H : Finset (Fin n)) :
    J.card ≤ H.card+1+finrank ℝ (constraints J x A H).ker := by
  let T := constraints J x A H
  have he := T.finrank_range_add_finrank_ker
  have h₁ : finrank ℝ (EuclideanSpace ℝ J) = J.card := by simp
  have h₂ : finrank ℝ (Option H → ℝ) = H.card+1 := by simp
  have hr := T.range.finrank_le
  change J.card ≤ H.card+1+finrank ℝ T.ker
  omega

theorem tangent {J : Finset (Fin n)} {x : Fin n → ℝ} {A : Fin n → Fin n → ℝ}
    {H : Finset (Fin n)} (v : (constraints J x A H).ker) :
    dot x (extend J v.val)=0 ∧ ∀ i ∈ H, dot (A i) (extend J v.val)=0 := by
  have he : constraints J x A H v.val = 0 := v.property
  constructor
  · rw [dot_extend]; exact congrFun he none
  · intro i hi
    rw [dot_extend]; exact congrFun he (some ⟨i,hi⟩)

end
end SpencerDiscrepancy.Face
