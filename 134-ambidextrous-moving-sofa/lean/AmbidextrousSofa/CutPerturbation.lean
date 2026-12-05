import AmbidextrousSofa.OrderedIntegral
import AmbidextrousSofa.Switch

namespace AmbidextrousSofa.Ordered
open Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-- Move all tied coordinates by the same amount. Every strict comparison of
the original finite vector persists on a common neighbourhood of zero. -/
theorem cuts_eventually_feasible {N : ℕ} {l r : ℝ} {p : Fin (N+2) → ℝ}
    (hp : p ∈ partitions N l r) (speed : ℝ → ℝ) (hl : speed l = 0) (hr : speed r = 0) :
    ∀ᶠ h : ℝ in 𝓝 0,
      (fun i => p i+h*speed (p i)) ∈ partitions N l r ∧
      ∀ i j, p i < p j → p i+h*speed (p i) < p j+h*speed (p j) := by
  have he (i j : Fin (N+2)) :
      ∀ᶠ h : ℝ in 𝓝 0, p i < p j → p i+h*speed (p i) < p j+h*speed (p j) := by
    by_cases h : p i < p j
    · have h₀ : p i+(0:ℝ)*speed (p i) < p j+(0:ℝ)*speed (p j) := by simpa using h
      have hh := Filter.Tendsto.eventually_lt (f:=fun h : ℝ => p i+h*speed (p i))
        (g:=fun h : ℝ => p j+h*speed (p j)) ((by fun_prop : Continuous (fun h : ℝ => p i+h*speed (p i))).continuousAt (x:=0))
        ((by fun_prop : Continuous (fun h : ℝ => p j+h*speed (p j))).continuousAt (x:=0)) h₀
      exact hh.mono (fun _ hx _ => hx)
    · exact Filter.Eventually.of_forall (fun _ hh => (h hh).elim)
  have hc : ∀ᶠ h : ℝ in 𝓝 0, ∀ i j : Fin (N+2),
      p i < p j → p i+h*speed (p i) < p j+h*speed (p j) :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (he i))
  filter_upwards [hc] with h hh
  refine ⟨⟨by simp [hp.1,hl],by simp [hp.2.1,hr],?_⟩,hh⟩
  intro i j hij
  rcases (hp.2.2 hij).lt_or_eq with h' | h'
  · exact (hh i j h').le
  · simp [h']

noncomputable def segmentList {N : ℕ} (p : Fin (N+2) → ℝ) : List (Fin (N+1)) :=
  (List.finRange (N+1)).filter (fun i => p i.castSucc < p i.succ)

theorem mem_segmentList {N : ℕ} (p : Fin (N+2) → ℝ) (i : Fin (N+1)) :
    i ∈ segmentList p ↔ p i.castSucc < p i.succ := by simp [segmentList]

theorem integrals_on_segments {N : ℕ} {l r : ℝ} {p : Fin (N+2) → ℝ} (hp : p ∈ partitions N l r)
    (f : Fin (N+1) → ℝ → ℝ) :
    (∑ i : Fin (N+1), ∫ x in p i.castSucc..p i.succ, f i x) =
      ((segmentList p).map (fun i => ∫ x in p i.castSucc..p i.succ, f i x)).sum := by
  rw [← List.sum_ofFn, List.ofFn_eq_map]
  simp only [segmentList]
  let F := fun i : Fin (N+1) => ∫ x in p i.castSucc..p i.succ, f i x
  have he (i : Fin (N+1)) (h : ¬ p i.castSucc < p i.succ) : F i = 0 := by
    have hh := (hp.2.2 (Fin.castSucc_le_succ i)).antisymm (le_of_not_gt h)
    simp [F,hh]
  change ((List.finRange _).map F).sum =
    (((List.finRange _).filter (fun i => p i.castSucc < p i.succ)).map F).sum
  generalize List.finRange (N+1) = ls
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    by_cases hh : p i.castSucc < p i.succ <;> simp [hh,ih,he]

/-- The nonzero intervals immediately before and after each interior cut
are unique, even if several intervening labels have zero duration. -/
theorem incident_segments {N : ℕ} {l r : ℝ} {p : Fin (N+2) → ℝ} (hp : p ∈ partitions N l r)
    {z : ℝ} (hz : z ∈ range p) (inside : z ∈ Ioo l r) :
    ∃ i j : Fin (N+1), i < j ∧
      p i.castSucc < z ∧ p i.succ = z ∧ p j.castSucc = z ∧ z < p j.succ ∧
      (∀ k : Fin (N+1), p k.castSucc < z → p k.succ = z → k=i) ∧
      (∀ k : Fin (N+1), p k.castSucc = z → z < p k.succ → k=j) := by
  classical
  let ties := Finset.univ.filter (fun k => p k=z)
  obtain ⟨k,hk⟩ := hz
  have hn : ties.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  let a := ties.min' hn
  let b := ties.max' hn
  have ha : p a=z := (Finset.mem_filter.mp (ties.min'_mem hn)).2
  have hb : p b=z := (Finset.mem_filter.mp (ties.max'_mem hn)).2
  have ab : a ≤ b := ties.min'_le _ (ties.max'_mem hn)
  have az : 0 < a.val := by
    by_contra! h
    have he : a=0 := Fin.ext (by change a.val=0; omega)
    rw [he,hp.1] at ha
    linarith [inside.1]
  have bz : b.val < N+1 := by
    by_contra! h
    have he : b=Fin.last (N+1) := Fin.ext (by change b.val=N+1; omega)
    rw [he,hp.2.1] at hb
    linarith [inside.2]
  let i : Fin (N+1) := ⟨a.val-1, by omega⟩
  let j : Fin (N+1) := ⟨b.val,bz⟩
  have hi : i.succ=a := Fin.ext (by dsimp [i]; omega)
  have hj : j.castSucc=b := rfl
  have pre : i.castSucc<a := by change a.val-1<a.val; omega
  have post : b<j.succ := by change b.val<b.val+1; omega
  have left : p i.castSucc < z := by
    refine lt_of_le_of_ne (ha ▸ hp.2.2 pre.le) ?_
    intro he
    exact pre.not_ge (ties.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
  have right : z < p j.succ := by
    refine lt_of_le_of_ne (hb ▸ hp.2.2 post.le) ?_
    intro he
    exact post.not_ge (ties.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm⟩))
  have iu (u v : Fin (N+1)) (h : u<v) : u.succ ≤ v.castSucc := h
  refine ⟨i,j,by change a.val-1<b.val; change a.val ≤ b.val at ab; omega,
    left, hi ▸ ha,hj ▸ hb,right,?_,?_⟩
  · intro k hkl hkr
    rcases lt_trichotomy k i with h | he | h
    · have hh := hp.2.2 (iu k i h)
      linarith only [left,hkr,hh]
    · exact he
    · have hh := hp.2.2 (iu i k h)
      rw [hi,ha] at hh
      linarith
  · intro k hkl hkr
    rcases lt_trichotomy k j with h | he | h
    · have hh := hp.2.2 (iu k j h)
      rw [hj,hb] at hh
      linarith
    · exact he
    · have hh := hp.2.2 (iu j k h)
      linarith only [right,hh,hkl]

end AmbidextrousSofa.Ordered
