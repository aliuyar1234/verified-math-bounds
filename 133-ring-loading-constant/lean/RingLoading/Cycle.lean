import RingLoading.Uncross

/-! The remaining split demands are sorted by their initial endpoints. The signed prefix bound gives a simultaneous bound on all cycle edges. -/

namespace RingLoading

private theorem enumerate {α : Type*} [Fintype α] (key : α → ℕ) (inj : Function.Injective key) :
    ∃ E : Fin (Fintype.card α) ≃ α, StrictMono (fun i => key (E i)) := by
  let _ : LinearOrder α := LinearOrder.lift' key inj
  let E := monoEquivOfFin α rfl
  exact ⟨E.toEquiv,fun _ _ lt => E.strictMono lt⟩

private theorem round_intervals {K : ℕ} (l r : Fin K → ℕ) (ordered : ∀ i, l i < r i)
    (d f : Fin K → ℝ) (hf : feasible d f) {D : ℝ} (hD : 0 ≤ D) (cap : ∀ i, d i ≤ D) :
    ∃ c : Fin K → Bool, ∀ e, total l r d (fun i => if c i then d i else 0) e ≤
      total l r d f e + (5/4)*D := by
  classical
  obtain ⟨g,hg,decr,cross⟩ := uncross l r d f hf
  let S := active d g
  let start (i : S) := l i.val
  have inj : Function.Injective start := by
    intro i j eq
    by_contra diff
    have ne : i.val ≠ j.val := fun H => diff (Subtype.ext H)
    have h := cross i.val i.property j.val j.property ne
    change l i.val = l j.val at eq
    unfold Cross at h; omega
  let m := Fintype.card S
  obtain ⟨E,mono⟩ := enumerate start inj
  let idx (i : Fin m) : Fin K := (E i).val
  have ltStart {i j : Fin m} (lt : i < j) : l (idx i) < l (idx j) := mono lt
  have cross' {i j : Fin m} (ne : i ≠ j) : Cross (l (idx i)) (r (idx i)) (l (idx j)) (r (idx j)) :=
    cross _ (E i).property _ (E j).property (fun h => ne (E.injective (Subtype.ext h)))
  have ltEnd {i j : Fin m} (lt : i < j) : r (idx i) < r (idx j) := by
    have H := cross' lt.ne; have := ltStart lt; unfold Cross at H; omega
  have overlap (i j : Fin m) : l (idx i) < r (idx j) := by
    rcases lt_trichotomy i j with p|rfl|p
    · exact lt_trans (ltStart p) (ordered _)
    · exact ordered _
    · have H := cross' p.ne; have := ltStart p; unfold Cross at H; omega
  obtain ⟨bits,round⟩ := crossing_changes (fun i => l (idx i)) (fun i => r (idx i))
    (StrictMono.monotone (fun _ _ h => ltStart h)) (StrictMono.monotone (fun _ _ h => ltEnd h))
    overlap (fun i => d (idx i)) (fun i => g (idx i)) hD (fun i => hg _) (fun i => cap _)
  let c (i : Fin K) := if h : i ∈ S then bits (E.symm ⟨i,h⟩) else decide (g i = d i)
  have on (i : Fin m) : c (idx i) = bits i := by
    dsimp only [c,idx]
    simp [(E i).property]
  have off (i : Fin K) (hi : i ∉ S) : (if c i then d i else 0) = g i := by
    have h := hg i
    have hh : ¬(0 < g i ∧ g i < d i) := fun H => hi (mem_active.mpr H)
    by_cases eq : g i = d i
    · simp [c,hi,eq]
    · have hlt : g i < d i := lt_of_le_of_ne h.2 eq
      have zero : g i = 0 := le_antisymm (le_of_not_gt (fun hp => hh ⟨hp,hlt⟩)) h.1
      simp only [c,hi,dite_false,decide_eq_true_eq,eq,ite_false]; exact zero.symm
  refine ⟨c,fun e => ?_⟩
  let Δ (i : Fin K) := contribution (l i) (r i) e (d i) (if c i then d i else 0) -
    contribution (l i) (r i) e (d i) (g i)
  have bound : (∑ i : Fin m, Δ (idx i)) ≤ (5/4)*D := by
    simpa only [Δ,on] using round e
  have sums : (∑ i, Δ i) = ∑ i : Fin m, Δ (idx i) := calc
    (∑ i, Δ i) = ∑ i ∈ S, Δ i :=
      (Finset.sum_subset S.subset_univ (fun i _ hi => by simp [Δ,off i hi])).symm
    _ = ∑ i : S, Δ i.val := (Finset.sum_coe_sort S Δ).symm
    _ = ∑ i : Fin m, Δ (idx i) := (E.sum_comp (fun i : S => Δ i.val)).symm
  have diff : total l r d (fun i => if c i then d i else 0) e-total l r d g e ≤ (5/4)*D := by
    simpa only [total,← Finset.sum_sub_distrib] using sums ▸ bound
  linarith [decr e]

end RingLoading

/-- Edge e runs from e to its cyclic successor. The clockwise arc includes its
starting edge and ends immediately before its terminal vertex. -/
def clockwiseEdge {N : ℕ} (s t e : Fin N) : Prop :=
  if s < t then s ≤ e ∧ e < t else s ≤ e ∨ e < t

instance {N : ℕ} (s t e : Fin N) : Decidable (clockwiseEdge s t e) := by
  unfold clockwiseEdge; split <;> infer_instance

/-- Load when a travels clockwise and b travels counterclockwise. -/
def splitLoad {N K : ℕ} (s t : Fin K → Fin N) (a b : Fin K → ℝ) (e : Fin N) : ℝ :=
  ∑ i, if clockwiseEdge (s i) (t i) e then a i else b i

/-- A true bit routes the entire demand clockwise. -/
def unsplittableLoad {N K : ℕ} (s t : Fin K → Fin N) (d : Fin K → ℝ)
    (c : Fin K → Bool) (e : Fin N) : ℝ :=
  splitLoad s t (fun i => if c i then d i else 0) (fun i => if c i then 0 else d i) e

namespace RingLoading

private theorem as_interval {N} (s t e : Fin N) (a b : ℝ) :
    (if clockwiseEdge s t e then a else b) =
      contribution (min s.val t.val) (max s.val t.val) e.val (a+b) (if s<t then a else b) := by
  by_cases h : s < t
  · have H : s.val ≤ t.val := h.le
    simp only [clockwiseEdge,h,ite_true,contribution,inside,min_eq_left H,max_eq_right H,Fin.le_def,Fin.lt_def,add_sub_cancel_left]
  · have H : t.val ≤ s.val := le_of_not_gt h
    have eq : (s.val ≤ e.val ∨ e.val < t.val) ↔ ¬(t.val ≤ e.val ∧ e.val < s.val) := by omega
    simp only [clockwiseEdge,h,ite_false,contribution,inside,min_eq_right H,max_eq_left H,Fin.le_def,Fin.lt_def,eq,ite_not,add_sub_cancel_right]

theorem cycle_bound {N K : ℕ} (s t : Fin K → Fin N) (ne : ∀ i, s i ≠ t i)
    (d a b : Fin K → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (sum : ∀ i, a i+b i=d i) (D : ℝ) (hD : 0 ≤ D) (cap : ∀ i, d i ≤ D) :
    ∃ c : Fin K → Bool, ∀ e : Fin N,
      unsplittableLoad s t d c e ≤ splitLoad s t a b e+(5/4)*D := by
  let l i := min (s i).val (t i).val
  let r i := max (s i).val (t i).val
  let f i := if s i < t i then a i else b i
  have ordered (i) : l i < r i := by
    have H : (s i).val ≠ (t i).val := fun e => ne i (Fin.ext e)
    dsimp [l,r]; omega
  have hf : feasible d f := by
    intro i
    have := sum i; have := ha i; have := hb i
    dsimp [f]; split <;> constructor <;> linarith
  obtain ⟨w,H⟩ := round_intervals l r ordered d f hf hD cap
  let c i := if s i < t i then w i else !(w i)
  refine ⟨c,fun e => ?_⟩
  have input : splitLoad s t a b e = total l r d f e.val := by
    unfold splitLoad total
    apply Finset.sum_congr rfl
    intro i _
    rw [as_interval,sum]
  have output : unsplittableLoad s t d c e = total l r d (fun i => if w i then d i else 0) e.val := by
    unfold unsplittableLoad splitLoad total
    apply Finset.sum_congr rfl
    intro i _
    rw [as_interval]
    dsimp only [l,r,c]
    by_cases lt : s i < t i <;> rcases Bool.eq_false_or_eq_true (w i) with B|B <;> simp [lt,B]
  rw [input,output]
  exact H e.val

end RingLoading
