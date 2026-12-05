import AmbidextrousSofa.CutPerturbation

namespace AmbidextrousSofa.Ordered
open Set Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable def cutMove (z y x : ℝ) : ℝ := if x=z then y else x

private theorem moved_value_feasible {N : ℕ} {l r : ℝ} {p : Fin (N+2) → ℝ}
    (hp : p ∈ partitions N l r) {z : ℝ} (hz : z ∈ Ioo l r) :
    ∀ᶠ y : ℝ in 𝓝 z, (fun i => cutMove z y (p i)) ∈ partitions N l r := by
  let speed := fun x : ℝ => if x=z then (1:ℝ) else 0
  have hh := cuts_eventually_feasible hp speed (by simp [speed,hz.1.ne]) (by simp [speed,hz.2.ne'])
  have ht : Tendsto (fun y : ℝ => y-z) (𝓝 z) (𝓝 0) := by
    simpa using (by fun_prop : Continuous (fun y : ℝ => y-z)).tendsto z
  filter_upwards [ht.eventually hh] with y hy
  convert hy.1 using 1
  funext i
  by_cases h : p i=z <;> simp [h,speed,cutMove]

noncomputable def labelScore {N : ℕ} (f : Fin (N+1) → ℝ → ℝ) (p : Fin (N+2) → ℝ) : ℝ :=
  ∑ k : Fin (N+1), ∫ x in p k.castSucc..p k.succ, f k x

theorem single_cut_difference {N : ℕ} {l r : ℝ} {p : Fin (N+2) → ℝ}
    (hp : p ∈ partitions N l r) (f : Fin (N+1) → ℝ → ℝ)
    (i j : Fin (N+1)) (hij : i < j) (z y : ℝ)
    (hi₁ : p i.castSucc < z) (hi₂ : p i.succ=z)
    (hj₁ : p j.castSucc=z) (hj₂ : z<p j.succ)
    (ui : ∀ k : Fin (N+1), p k.castSucc < z → p k.succ=z → k=i)
    (uj : ∀ k : Fin (N+1), p k.castSucc=z → z<p k.succ → k=j) :
    labelScore f (fun k => cutMove z y (p k))-labelScore f p =
    switchScore (f i) (f j) (p i.castSucc) (p j.succ) y -
    switchScore (f i) (f j) (p i.castSucc) (p j.succ) z := by
  classical
  let A := fun k : Fin (N+1) =>
    (∫ x in cutMove z y (p k.castSucc)..cutMove z y (p k.succ), f k x) -
      ∫ x in p k.castSucc..p k.succ, f k x
  have nil (k : Fin (N+1)) (h₁ : k ≠ i) (h₂ : k ≠ j) : A k = 0 := by
    have hle := hp.2.2 (Fin.castSucc_le_succ k)
    by_cases h : p k.castSucc = z
    · have h' : p k.succ=z := by
        rcases (h ▸ hle).lt_or_eq with hh | hh
        · exact (h₂ (uj k h hh)).elim
        · exact hh.symm
      simp [A,h,h']
    · have h' : p k.succ ≠ z := by
        intro he
        exact h₁ (ui k (lt_of_le_of_ne (he ▸ hle) h) he)
      simp [A,cutMove,h,h']
  have he (k) : A k = (if k=i then A i else 0)+(if k=j then A j else 0) := by
    by_cases h : k=i
    · subst k; simp [hij.ne]
    · by_cases h' : k=j
      · subst k; simp [hij.ne']
      · simp [h,h',nil k h h']
  unfold labelScore
  rw [← Finset.sum_sub_distrib]
  change ∑ k, A k = _
  calc
    _ = ∑ k, ((if k=i then A i else 0)+(if k=j then A j else 0)) := Finset.sum_congr rfl (fun k _ => he k)
    _ = A i+A j := by simp [Finset.sum_add_distrib]
    _ = _ := by
      simp only [A,cutMove,hi₂,hj₁,ite_eq_right hi₁.ne,ite_eq_right hj₂.ne',ite_true,switchScore]
      ring

theorem access_optimal_switch {N : ℕ} (f : Fin (N+1) → ℝ → ℝ) {l r : ℝ}
    {p : Fin (N+2) → ℝ} (hp : p ∈ partitions N l r)
    (opt : ∀ p' ∈ partitions N l r, labelScore f p' ≤ labelScore f p)
    {z : ℝ} (hz : z ∈ range p) (inside : z ∈ Ioo l r) :
    ∃ i j : Fin (N+1), i < j ∧ p i.castSucc < z ∧ p i.succ=z ∧ p j.castSucc=z ∧ z<p j.succ ∧
      IsLocalMax (switchScore (f i) (f j) (p i.castSucc) (p j.succ)) z := by
  obtain ⟨i,j,hij,hi₁,hi₂,hj₁,hj₂,ui,uj⟩ := incident_segments hp hz inside
  refine ⟨i,j,hij,hi₁,hi₂,hj₁,hj₂,?_⟩
  filter_upwards [moved_value_feasible hp inside] with y hy
  have h := single_cut_difference hp f i j hij z y hi₁ hi₂ hj₁ hj₂ ui uj
  linarith only [h, opt _ hy]

end AmbidextrousSofa.Ordered
