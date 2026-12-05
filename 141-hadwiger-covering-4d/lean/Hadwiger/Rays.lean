import Hadwiger.Illumination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Set.Finite.Lemmas

open Set
open scoped Topology

namespace Hadwiger

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem convex_light {K : Set E} (hc : Convex ℝ K) (u : E) : Convex ℝ (light K u) := by
  rintro x ⟨s,hs,hx⟩ y ⟨t,ht,hy⟩ a b ha hb hab
  refine ⟨a*s+b*t, ?_, ?_⟩
  · by_cases h : a = 0
    · have : b = 1 := by linarith
      simpa [h,this] using ht
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm h)) hs) (mul_nonneg hb ht.le)
  · convert hc.interior hx hy ha hb hab using 1
    simp only [smul_add, smul_smul, add_smul]
    abel

theorem light_mix {K : Set E} (hc : Convex ℝ K) {c y u : E} (hcK : c ∈ K)
    (hy : y ∈ light K u) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (1-r) • c + r • y ∈ light K u := by
  obtain ⟨s,hs,hy⟩ := hy
  refine ⟨r*s,mul_pos hr hs,?_⟩
  simpa [smul_add, smul_smul, add_assoc] using
    hc.combo_self_interior_mem_interior hcK hy (sub_nonneg.mpr hr') hr (sub_add_cancel 1 r)

theorem body_subset_closure_light {K : Set E} (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (u : E) : K ⊆ closure (light K u) := by
  exact subset_closure.trans ((hc.closure_interior_eq_closure_of_nonempty_interior hi) ▸
    closure_mono (interior_subset_light K u))

/-- If a light misses c, one supporting functional at c is strictly smaller
on the entire open shadow. -/
theorem separate_missed_light {K : Set E} (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {c u : E} (hm : c ∉ light K u) :
    ∃ f : E →L[ℝ] ℝ, (∀ x ∈ K, f x ≤ f c) ∧ ∀ y ∈ light K u, f y < f c := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point (convex_light hc u) (isOpen_light K u) hm
  refine ⟨f, ?_, hf⟩
  exact (body_subset_closure_light hc hi u).trans
    (closure_minimal (fun y hy => (hf y hy).le) (isClosed_le f.continuous continuous_const))

def Cube {n : ℕ} (d : ℝ) : Set (Fin n → ℝ) := {x | ∀ k, 0 ≤ x k ∧ x k ≤ d}

def OnSide (d t : ℝ) : Prop := t = 0 ∨ t = d

/-- Exit a cube in a coordinate which actually moves. This includes rays
along facets and along their boundaries. -/
theorem ray_to_side {n : ℕ} {d s : ℝ} {x v : Fin n → ℝ} (hx : x ∈ Cube d)
    (hs : 0 ≤ s) (hxs : x + s • v ∈ Cube d) (hv : v ≠ 0) :
    ∃ t : ℝ, s ≤ t ∧ x + t • v ∈ Cube d ∧
      ∃ j, v j ≠ 0 ∧ OnSide d (x j + t * v j) := by
  classical
  let moving : Set (Fin n) := {j | v j ≠ 0}
  have hm : moving.Nonempty := by
    by_contra h
    apply hv
    funext j
    by_contra hj
    exact h ⟨j,hj⟩
  let limit (j : Fin n) := if 0 < v j then (d-x j)/v j else x j/(-v j)
  obtain ⟨j,hj,hmin⟩ := Set.exists_min_image moving limit (Set.toFinite _) hm
  have hjv : v j ≠ 0 := hj
  have hcrit (k) (hk : k ∈ moving) (r : ℝ) (hr : 0 ≤ r) :
      (0 ≤ x k + r * v k ∧ x k + r * v k ≤ d) ↔ r ≤ limit k := by
    have hkv : v k ≠ 0 := hk
    have hxk := hx k
    by_cases hpos : 0 < v k
    · simp [limit, hpos, le_div_iff₀ hpos]
      constructor
      · intro h
        linarith
      · intro h
        constructor
        · exact add_nonneg hxk.1 (mul_nonneg hr hpos.le)
        · linarith
    · have hneg : 0 < -v k := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hpos) hkv)
      simp [limit,hpos,le_div_iff₀ hneg]
      constructor
      · intro h
        linarith
      · intro h
        constructor
        · linarith
        · nlinarith [mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_gt hpos)]
  have hsle := (hcrit j hj s hs).mp (hxs j)
  refine ⟨limit j,hsle,?_,j,hjv,?_⟩
  · intro k
    by_cases hk : v k = 0
    · simpa [hk] using hx k
    · exact (hcrit k hk _ (hs.trans hsle)).mpr (hmin k hk)
  · by_cases hp : 0 < v j
    · right
      simp [limit,hp,div_mul_cancel₀ _ hjv]
    · left
      simp [limit,hp,div_neg, hjv]

/-- Every point of a contacted facet apart from the chosen contact is
covered by the lights covering its lower-dimensional boundary. -/
theorem facet_except_contact {n : ℕ} {K : Set (Fin n → ℝ)} (hc : Convex ℝ K)
    {ι : Type*} (u : ι → Fin n → ℝ) {d : ℝ} {i : Fin n} {b : ℝ}
    (cover : ∀ y ∈ Cube d, y i = b → (∃ j, j ≠ i ∧ OnSide d (y j)) →
      ∃ a, y ∈ light K (u a))
    {c : Fin n → ℝ} (hcK : c ∈ K) (hcf : c ∈ Cube d) (hci : c i = b)
    {x : Fin n → ℝ} (hxf : x ∈ Cube d) (hxi : x i = b) (hne : x ≠ c) :
    ∃ a, x ∈ light K (u a) := by
  have hv : x - c ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨t,ht,hq,j,hj,hside⟩ := ray_to_side hcf (s := 1) zero_le_one
    (v := x - c) (by simpa using hxf) hv
  have hzero : (x - c) i = 0 := by simp [hxi,hci]
  have hji : j ≠ i := fun e => hj (e ▸ hzero)
  obtain ⟨a,ha⟩ := cover _ hq (by simp [hzero,hci]) ⟨j,hji,hside⟩
  have htpos : 0 < t := zero_lt_one.trans_le ht
  have hm := light_mix hc hcK ha (inv_pos.mpr htpos) ((inv_le_one₀ htpos).mpr ht)
  refine ⟨a, ?_⟩
  convert hm using 1
  simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul, sub_smul]
  abel

end Hadwiger
