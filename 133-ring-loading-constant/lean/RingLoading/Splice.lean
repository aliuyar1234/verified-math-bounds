import RingLoading.Chain
import RingLoading.Path

/-! Splicing a first walk to a translated second walk bounds every cut. A reserved final demand is chosen after seeing the prefix endpoint. -/

namespace RingLoading

private theorem walk_legal {m u v} (P : Walk m u v) (i : ℕ) (hi : i < m) :
    Legal (u i) (v i) (P.p i) (P.p (i+1)) := by
  rw [P.step i hi]
  cases b : P.bit i <;> simp [Legal,move]

private theorem splice {m u v z t} (pieces : Pieces m u v z t) :
    ∃ p : Seq, (∀ i < m, Legal (u i) (v i) (p i) (p (i+1))) ∧
      ∀ k ≤ m, |2*p k-p 0-(p m+z)| ≤ 1+t := by
  obtain ⟨Q,P,j,hj,H⟩ := pieces
  let e := Q.p j-P.p j
  let p (i : ℕ) := if i ≤ j then Q.p i else P.p i+e
  have left (i : ℕ) (hi : i ≤ j) : p i = Q.p i := by simp [p,hi]
  have right (i : ℕ) (hi : j ≤ i) : p i = P.p i+e := by
    rcases hi.eq_or_lt with rfl | hi
    · simp [p,e]
    · simp [p,not_le.mpr hi]
  refine ⟨p,?_,?_⟩
  · intro i hi
    by_cases h : i < j
    · simpa only [left i (by omega),left (i+1) (by omega)] using walk_legal Q i hi
    · rw [right i (by omega),right (i+1) (by omega)]
      simpa [Legal] using walk_legal P i hi
  · intro k hk
    rw [left 0 (by omega),right m hj]
    let A := Q.p 0+P.p m+z-1
    change |A| + |e| ≤ t at H
    have H₁ := le_abs_self A; have H₂ := neg_le_abs A
    have H₃ := le_abs_self e; have H₄ := neg_le_abs e
    dsimp [A] at H₁ H₂
    by_cases h : k ≤ j
    · rw [left k h]
      have := Q.strip k hk
      apply abs_le.mpr; constructor <;> linarith
    · rw [right k (by omega)]
      have := P.strip k hk
      apply abs_le.mpr; constructor <;> linarith

theorem regular_path {m u v h} (hd : Sizes m u v) (reg : Regular m u v h)
    (hh : 0 ≤ h) (hh' : h ≤ 1/4) {ε : ℝ} (he : 0 < ε) : PathBound m u v (1+h+ε) := by
  obtain ⟨W,F,S⟩ := forward_exists hd (a := 1/2) (by constructor <;> norm_num)
  have he₁ := W.strip m le_rfl
  have pcs := chain (z := 0) hd reg hh W F
    (by rw [S]; norm_num [Safe])
    (by dsimp [Safe]; constructor <;> constructor <;> linarith)
    (by rw [S]; apply abs_le.mpr; constructor <;> linarith) he
  obtain ⟨p,l,H⟩ := splice pcs
  exact ⟨p,l,fun k hk => by simpa [add_assoc] using H k hk⟩

theorem reserved_path {m u v h} (hd : Sizes (m+1) u v) (reg : Regular m u v h)
    (hh : 0 ≤ h) (hh' : h ≤ 1/4) (lastSize : u m+v m ≤ 1-2*h)
    {ε : ℝ} (he : 0 < ε) : PathBound (m+1) u v (1+h+ε) := by
  let a := max (u m) h
  have sz := hd m (by omega)
  have a₀ : u m ≤ a := le_max_left _ _
  have a₁ : h ≤ a := le_max_right _ _
  have a₂ : a ≤ 1-v m := max_le (by linarith) (by linarith)
  have a₃ : a ≤ 1-h := max_le (by linarith) (by linarith)
  have hprefix : Sizes m u v := fun i hi => hd i (by omega)
  obtain ⟨W,F,S⟩ := forward_exists hprefix (a := a) (by constructor <;> linarith)
  have endW := W.strip m le_rfl
  let z := if W.p m ≤ 1-v m then v m else -u m
  have zlegal : z = -u m ∨ z = v m := by dsimp [z]; split <;> simp
  have bounds : Safe z a ∧ Safe z (1-z-W.p m) := by
    dsimp [z,Safe]; split <;> refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩ <;> linarith
  have pcs := chain hprefix reg hh W F (S ▸ bounds.1) bounds.2
    (by rw [S]; have := bounds.2.1; apply abs_le.mpr; constructor <;> linarith) he
  obtain ⟨p,l,H⟩ := splice pcs
  let q (i : ℕ) := if i ≤ m then p i else p m+z
  have qEnd : q (m+1) = p m+z := by simp [q]
  refine ⟨q,?_,?_⟩
  · intro i hi
    rcases (show i ≤ m by omega).eq_or_lt with rfl | h
    · simpa [q,Legal] using zlegal
    · simpa [q,h.le,show i+1 ≤ m by omega] using l i h
  · intro k hk
    rw [qEnd,show q 0 = p 0 by simp [q]]
    by_cases Hk : k ≤ m
    · simpa [q,Hk,add_assoc] using H k Hk
    · have E : k = m+1 := by omega
      rw [E,qEnd]
      have H0 := abs_le.mp (H 0 (by omega))
      apply abs_le.mpr
      constructor <;> linarith

end RingLoading
