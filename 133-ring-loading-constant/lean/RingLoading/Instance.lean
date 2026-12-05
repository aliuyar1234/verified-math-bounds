import RingLoading.Splice

/-! Signed rotation moves one exceptional demand to the final position. Scaling restores the original demand units. -/

namespace RingLoading

def rotate (m j : ℕ) (u v : Seq) (i : ℕ) := if i < m-j then u (j+i) else v (i-(m-j))

private theorem unrotate {m j u v B} (hj : j ≤ m)
    (cert : PathBound m (rotate m j u v) (rotate m j v u) B) : PathBound m u v B := by
  obtain ⟨q,l,H⟩ := cert
  let p (k : ℕ) := if k ≤ j then -q (m-j+k) else q (k-j)-q 0-q m
  have left (k : ℕ) (hk : k ≤ j) : p k = -q (m-j+k) := by simp [p,hk]
  have right (k : ℕ) (hk : j ≤ k) : p k = q (k-j)-q 0-q m := by
    rcases hk.eq_or_lt with rfl | hk
    · simp [p,Nat.sub_add_cancel hj]
    · simp [p,not_le.mpr hk]
  refine ⟨p,?_,?_⟩
  · intro i hi
    by_cases h : i < j
    · rw [left i (by omega),left (i+1) (by omega)]
      have L := l (m-j+i) (by omega)
      simp only [rotate,show ¬m-j+i < m-j by omega,ite_false,
        show m-j+i-(m-j) = i by omega] at L
      rw [← Nat.add_assoc]
      rcases L with L | L <;> unfold Legal <;>
        first | left; linarith | right; linarith
    · rw [right i (by omega),right (i+1) (by omega),show i+1-j = (i-j)+1 by omega]
      have L := l (i-j) (by omega)
      simp only [rotate,show i-j < m-j by omega,ite_true,show j+(i-j) = i by omega] at L
      simpa [Legal] using L
  · intro k hk
    rw [left 0 (by omega),right m hj,Nat.add_zero]
    by_cases h : k ≤ j
    · rw [left k h]
      have G := abs_le.mp (H (m-j+k) (by omega))
      apply abs_le.mpr; constructor <;> linarith
    · rw [right k (by omega)]
      have G := abs_le.mp (H (k-j) (by omega))
      apply abs_le.mpr; constructor <;> linarith

def GoodSize (u v h : ℝ) : Prop := u+v ≤ 2*h ∨ 1-2*h ≤ u+v

theorem unit_instance {m : ℕ} (u v : Fin m → ℝ)
    (sz : ∀ i, 0 ≤ u i ∧ 0 ≤ v i ∧ u i+v i ≤ 1) {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (exc : ∀ i j, i ≠ j → GoodSize (u i) (v i) h ∨ GoodSize (u j) (v j) h) :
    FinBound u v (1+h) := by
  classical
  let U := extend u
  let V := extend v
  have hd : Sizes m U V := by
    intro i hi
    simpa [U,V,extend,hi] using sz ⟨i,hi⟩
  apply fin_closed
  intro ε he
  suffices C : PathBound m U V (1+h+ε) by simpa [U,V] using path_to_fin C
  by_cases allGood : ∀ i, GoodSize (u i) (v i) h
  · apply regular_path hd _ hh hh' he
    intro i hi
    simpa [GoodSize,U,V,extend,hi] using allGood ⟨i,hi⟩
  push Not at allGood
  obtain ⟨e,heBad⟩ := allGood
  cases m with
  | zero => exact Fin.elim0 e
  | succ n =>
    let j := e.val+1
    have jpos : 0 < j := Nat.zero_lt_succ _
    have hj : j ≤ n+1 := e.isLt
    let A := rotate (n+1) j U V
    let B := rotate (n+1) j V U
    have good (i : ℕ) (hi : i < n+1) (hne : i ≠ e.val) : GoodSize (U i) (V i) h := by
      have g := (exc e ⟨i,hi⟩ (fun H => hne (congrArg Fin.val H).symm)).resolve_left heBad
      simpa [U,V,extend,hi] using g
    apply unrotate hj
    apply reserved_path (u := A) (v := B) _ _ hh hh' _ he
    · intro i hi
      dsimp [A,B,rotate]
      split
      · exact hd _ (by omega)
      · obtain ⟨p,q,d⟩ := hd (i-(n+1-j)) (by omega)
        exact ⟨q,p,by linarith⟩
    · intro i hi
      dsimp [A,B,rotate]
      split
      · exact good (j+i) (by omega) (by dsimp [j]; omega)
      · rw [add_comm]
        exact good _ (by omega) (by dsimp [j] at *; omega)
    · have hlast : n-(n+1-j) = e.val := by dsimp [j]; omega
      have hbad : ¬ GoodSize (U e.val) (V e.val) h := by simpa [U,V] using heBad
      unfold GoodSize at hbad
      simp only [A,B,rotate,show ¬n < n+1-j by omega,ite_false,hlast]
      rcases lt_or_ge (U e.val + V e.val) (1-2*h) with H | H
      · linarith
      · exact (hbad (Or.inr H)).elim

theorem rescale {m : ℕ} (u v : Fin m → ℝ) (D C : ℝ) (hD : 0 ≤ D)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u i + v i ≤ D)
    (normalized : 0 < D → FinBound (fun i => u i / D) (fun i => v i / D) C) :
    FinBound u v (C * D) := by
  rcases hD.eq_or_lt with rfl | pos
  · refine ⟨fun _ => 0,fun i => Or.inl (by linarith [hu i,hv i,hd i]),?_⟩
    simp [cutSum]
  obtain ⟨w,hw,H⟩ := normalized pos
  let z i := w i * D
  have sums (k : ℕ) : cutSum z k = cutSum w k * D := by
    unfold cutSum
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.val < k <;> simp [h,z]
  refine ⟨z,fun i => ?_,fun k => ?_⟩
  · rcases hw i with L | R
    · left; simp [z,L,neg_mul,div_mul_cancel₀ _ pos.ne']
    · right; simp [z,R,div_mul_cancel₀ _ pos.ne']
  · rw [sums,sums,show 2*(cutSum w k.val*D)-cutSum w m*D = (2*cutSum w k.val-cutSum w m)*D by ring,
      abs_mul,abs_of_pos pos]
    exact mul_le_mul_of_nonneg_right (H k) pos.le

theorem scaled_instance {m : ℕ} (D h : ℝ) (hD : 0 ≤ D) (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (u v : Fin m → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u i+v i ≤ D)
    (exc : ∀ i j, i ≠ j →
      (u i+v i ≤ 2*h*D ∨ (1-2*h)*D ≤ u i+v i) ∨
      (u j+v j ≤ 2*h*D ∨ (1-2*h)*D ≤ u j+v j)) : FinBound u v ((1+h)*D) := by
  apply rescale u v D (1+h) hD hu hv hd
  intro pos
  let U i := u i/D
  let V i := v i/D
  have sz (i) : 0 ≤ U i ∧ 0 ≤ V i ∧ U i+V i ≤ 1 := by
    refine ⟨div_nonneg (hu i) pos.le,div_nonneg (hv i) pos.le,?_⟩
    simp only [U,V,← add_div,div_le_iff₀ pos,one_mul]; exact hd i
  have equiv (i) : GoodSize (U i) (V i) h ↔ (u i+v i ≤ 2*h*D ∨ (1-2*h)*D ≤ u i+v i) := by
    simp [GoodSize,U,V,← add_div,div_le_iff₀ pos,le_div_iff₀ pos]
  exact unit_instance U V sz hh hh' (fun i j ne =>
    (exc i j ne).imp (equiv i).mpr (equiv j).mpr)

end RingLoading
