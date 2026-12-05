import Hadwiger.SkeletonLights
import Mathlib.Data.Fintype.EquivFin

open Set
open scoped BigOperators

namespace Hadwiger

def RelSide (d : ℝ) (c : Point) (i : Fin 4) : Prop := ∀ j, j ≠ i → 0 < c j ∧ c j < d

theorem facet_fill {K : Set Point} (hc : Convex ℝ K) {ι : Type*} (u : ι → Point)
    {d : ℝ} (skeleton : ∀ x, SkeletonAt d x → ∃ a, x ∈ light K (u a))
    {c : Point} (ck : c ∈ K) (cf : c ∈ Cube d) (i : Fin 4) (side : OnSide d (c i))
    (lit : ∃ a, c ∈ light K (u a)) :
    ∀ x ∈ Cube d, x i = c i → ∃ a, x ∈ light K (u a) := by
  intro x hx hxi
  by_cases eq : x = c
  · simpa [eq] using lit
  · apply facet_except_contact hc u (i := i) _ ck cf rfl hx hxi eq
    rintro y hy hyi ⟨j,hji,hj⟩
    exact skeleton y ⟨hy,i,j,Ne.symm hji,hyi ▸ side,hj⟩

theorem cube_fill {K : Set Point} (hc : Convex ℝ K) {ι : Type*} (u : ι → Point)
    {d : ℝ} {c : Point} (ck : c ∈ K) (cf : c ∈ Cube d) (lit : ∃ a, c ∈ light K (u a))
    (boundary : ∀ y ∈ Cube d, ∀ j, OnSide d (y j) → ∃ a, y ∈ light K (u a)) :
    ∀ x ∈ Cube d, ∃ a, x ∈ light K (u a) := by
  intro x hx
  by_cases eq : x = c
  · simpa [eq] using lit
  obtain ⟨t,ht,hy,j,_,hj⟩ := ray_to_side cf (s := 1) zero_le_one
    (v := x-c) (by simpa using hx) (sub_ne_zero.mpr eq)
  obtain ⟨a,ha⟩ := boundary _ hy j hj
  have hp := zero_lt_one.trans_le ht
  have hm := light_mix hc ck ha (inv_pos.mpr hp) ((inv_le_one₀ hp).mpr ht)
  refine ⟨a,?_⟩
  convert hm using 1
  simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hp.ne',one_smul,sub_smul]
  abel

/-- Pad an indexed direction family to the promised cardinality. -/
theorem pad_lights {K : Set Point} {ι : Type*} [Fintype ι] [Nonempty ι] {N : ℕ}
    (hN : Fintype.card ι ≤ N) (u : ι → Point) (hn : ∀ i, u i ≠ 0)
    (hu : ∀ x ∈ K, ∃ i, x ∈ light K (u i)) :
    ∃ v : Fin N → Point, (∀ i, v i ≠ 0) ∧ ∀ x ∈ K, ∃ i, x ∈ light K (v i) := by
  classical
  let e := Fintype.equivFin ι
  let idx (j : Fin N) : ι := if h : j.val < Fintype.card ι then e.symm ⟨j,h⟩ else Classical.arbitrary ι
  refine ⟨u ∘ idx,fun j => hn _,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := hu x hx
  refine ⟨Fin.castLE hN (e i),?_⟩
  simpa [idx,Function.comp_def,(e i).isLt] using hi

theorem interior_cube_coords {K : Set Point} (box : K ⊆ Cube 1) {o : Point}
    (ho : o ∈ interior K) (i : Fin 4) : 0 < o i ∧ o i < 1 := by
  have eq : Cube 1 = Set.univ.pi (fun _ : Fin 4 => Icc (0 : ℝ) 1) := by
    ext x
    exact mem_univ_pi.symm
  have h := interior_mono box ho
  rw [eq,interior_pi_set Set.finite_univ] at h
  simpa using mem_univ_pi.mp h i

end Hadwiger
