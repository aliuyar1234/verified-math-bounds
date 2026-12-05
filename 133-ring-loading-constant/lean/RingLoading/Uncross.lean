import RingLoading.Intervals

/-! Two noncrossing split demands can be adjusted along disjoint arcs until one becomes unsplit. The total load on each edge weakly decreases. -/

namespace RingLoading

def total {K : ℕ} (l r : Fin K → ℕ) (d f : Fin K → ℝ) (e : ℕ) : ℝ :=
  ∑ i, contribution (l i) (r i) e (d i) (f i)

def feasible {K : ℕ} (d f : Fin K → ℝ) : Prop := ∀ i, 0 ≤ f i ∧ f i ≤ d i

noncomputable def active {K : ℕ} (d f : Fin K → ℝ) :=
  Finset.univ.filter (fun i => 0 < f i ∧ f i < d i)

@[simp] theorem mem_active {K : ℕ} {d f : Fin K → ℝ} {i} :
    i ∈ active d f ↔ 0 < f i ∧ f i < d i := by simp [active]

private def preferred (b : Bool) (l r e : ℕ) : Prop :=
  if b then inside l r e else ¬inside l r e

private theorem disjoint_of_nonCross {l r L R : ℕ} (h : ¬ Cross l r L R) :
    ∃ b c, ∀ e, ¬(preferred b l r e ∧ preferred c L R e) := by
  by_cases dis : r ≤ L ∨ R ≤ l
  · exact ⟨true,true,fun e => by simp [preferred,inside]; omega⟩
  by_cases nested : l ≤ L ∧ R ≤ r
  · exact ⟨false,true,fun e => by simp [preferred,inside]; omega⟩
  by_cases nested' : L ≤ l ∧ r ≤ R
  · exact ⟨true,false,fun e => by simp [preferred,inside]; omega⟩
  exfalso; apply h; unfold Cross; omega

private def room (b : Bool) (d f : ℝ) := if b then d-f else f
private def shift (b : Bool) (f δ : ℝ) := if b then f+δ else f-δ

private theorem shift_ok {d f δ : ℝ} {b : Bool} (hd : 0 ≤ f ∧ f ≤ d)
    (hδ : 0 ≤ δ) (le : δ ≤ room b d f) :
    0 ≤ shift b f δ ∧ shift b f δ ≤ d := by
  cases b <;> simp [room,shift] at * <;> constructor <;> linarith

private theorem shift_done (b : Bool) (d f : ℝ) :
    ¬(0 < shift b f (room b d f) ∧ shift b f (room b d f) < d) := by
  cases b <;> simp [shift,room]

private noncomputable def change (b : Bool) (l r e : ℕ) (δ : ℝ) : ℝ := by
  classical
  exact if preferred b l r e then δ else -δ

private theorem difference (b : Bool) (l r e : ℕ) (d f δ : ℝ) :
    contribution l r e d (shift b f δ) - contribution l r e d f = change b l r e δ := by
  classical
  by_cases h : inside l r e <;> cases b <;> simp [contribution,shift,change,preferred,h]

private theorem reduce_pair {K : ℕ} (l r : Fin K → ℕ) (d f : Fin K → ℝ)
    (hf : feasible d f) {i j : Fin K} (hi : i ∈ active d f) (hj : j ∈ active d f)
    (ne : i ≠ j) (bad : ¬ Cross (l i) (r i) (l j) (r j)) :
    ∃ g, feasible d g ∧ (active d g).card < (active d f).card ∧
      ∀ e, total l r d g e ≤ total l r d f e := by
  classical
  obtain ⟨b,c,dis⟩ := disjoint_of_nonCross bad
  let A := room b (d i) (f i)
  let B := room c (d j) (f j)
  let δ := min A B
  have posA : 0 < A := by have H := mem_active.mp hi; cases b <;> simp [A,room] <;> linarith
  have posB : 0 < B := by have H := mem_active.mp hj; cases c <;> simp [B,room] <;> linarith
  have pos : 0 ≤ δ := le_min posA.le posB.le
  let g k := if k=i then shift b (f i) δ else if k=j then shift c (f j) δ else f k
  have gi : g i = shift b (f i) δ := by simp [g]
  have gj : g j = shift c (f j) δ := by simp [g,ne.symm]
  have other (k) (p : k ≠ i) (q : k ≠ j) : g k = f k := by simp [g,p,q]
  refine ⟨g,?_,?_,?_⟩
  · intro k
    by_cases p : k=i
    · subst k; rw [gi]; exact shift_ok (hf i) pos (min_le_left A B)
    by_cases q : k=j
    · subst k; rw [gj]; exact shift_ok (hf j) pos (min_le_right A B)
    rw [other k p q]; exact hf k
  · apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro k hk
      by_cases p : k=i
      · simpa [p] using hi
      by_cases q : k=j
      · simpa [q] using hj
      simpa only [mem_active,other k p q] using hk
    · intro eq
      rcases le_total A B with h|h
      · have hk := mem_active.mp (eq.symm ▸ hi : i ∈ active d g)
        rw [gi,show δ = A from min_eq_left h] at hk
        exact shift_done b _ _ hk
      · have hk := mem_active.mp (eq.symm ▸ hj : j ∈ active d g)
        rw [gj,show δ = B from min_eq_right h] at hk
        exact shift_done c _ _ hk
  · intro e
    let x := change b (l i) (r i) e δ
    let y := change c (l j) (r j) e δ
    have del (k : Fin K) :
        contribution (l k) (r k) e (d k) (g k)-contribution (l k) (r k) e (d k) (f k) =
        (if k=i then x else 0)+(if k=j then y else 0) := by
      by_cases p : k=i
      · subst k; simp [gi,difference,ne,x]
      by_cases q : k=j
      · subst k; simp [gj,difference,ne.symm,y]
      simp [other k p q,p,q]
    have eq : total l r d g e-total l r d f e=x+y := by
      simp only [total,← Finset.sum_sub_distrib,del,Finset.sum_add_distrib]
      simp
    have neg : x+y ≤ 0 := by
      dsimp [x,y,change]
      have := dis e
      split_ifs <;> first | contradiction | linarith | tauto
    linarith

theorem uncross {K : ℕ} (l r : Fin K → ℕ) (d f : Fin K → ℝ) (hf : feasible d f) :
    ∃ g, feasible d g ∧ (∀ e, total l r d g e ≤ total l r d f e) ∧
      ∀ i ∈ active d g, ∀ j ∈ active d g, i ≠ j → Cross (l i) (r i) (l j) (r j) := by
  classical
  suffices go : ∀ n, ∀ f : Fin K → ℝ, feasible d f → (active d f).card = n →
      ∃ g, feasible d g ∧ (∀ e, total l r d g e ≤ total l r d f e) ∧
        ∀ i ∈ active d g, ∀ j ∈ active d g, i ≠ j → Cross (l i) (r i) (l j) (r j) from
    go _ f hf rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hf size
    by_cases allCross : ∀ i ∈ active d f, ∀ j ∈ active d f, i ≠ j → Cross (l i) (r i) (l j) (r j)
    · exact ⟨f,hf,fun _ => le_rfl,allCross⟩
    push Not at allCross
    obtain ⟨i,hi,j,hj,diff,fail⟩ := allCross
    obtain ⟨g,hg,smaller,decr⟩ := reduce_pair l r d f hf hi hj diff fail
    obtain ⟨w,hw,loads,cross⟩ := ih _ (by omega) g hg rfl
    exact ⟨w,hw,fun e => (loads e).trans (decr e),cross⟩

end RingLoading
