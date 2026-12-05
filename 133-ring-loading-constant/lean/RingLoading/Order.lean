import RingLoading.Walk

/-! For separated greedy walks, the change in their relative order counts the difference in large upward steps. -/

namespace RingLoading

def separated {m u v} (h : ℝ) (P Q : Walk m u v) : Prop :=
  ∀ k ≤ m, h < |P.p k - Q.p k|

theorem forward_gap {m u v h} {P Q : Walk m u v} (hd : Sizes m u v)
    (hp : Forward P) (hq : Forward Q) (hs : separated h P Q)
    (h0 : |P.p 0-Q.p 0| ≤ 1-h) :
    ∀ k ≤ m, |P.p k-Q.p k| ≤ 1-h := by
  intro k
  induction k with
  | zero => exact fun _ => h0
  | succ i ih =>
    intro hi
    have him : i < m := by omega
    have old := abs_le.mp (ih (by omega))
    have gap := lt_abs.mp (hs i (by omega))
    have sp := P.step i him
    have sq := Q.step i him
    have gp := hp i him
    have gq := hq i him
    have sz := hd i him
    have := le_abs_self (P.p i - Q.p i)
    rcases hp' : P.bit i <;> rcases hq' : Q.bit i <;>
      simp [hp',hq',move] at sp sq gp gq <;> apply abs_le.mpr <;> constructor <;>
      rcases gap with H | H <;> linarith

noncomputable def orderBit (x y : ℝ) : ℤ := if x > y then 1 else 0

noncomputable def upCount {m u v} (h : ℝ) (P : Walk m u v) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, if 2*h < u i+v i ∧ P.bit i = true then 1 else 0

def Regular (m : ℕ) (u v : Seq) (h : ℝ) : Prop :=
  ∀ i < m, u i + v i ≤ 2*h ∨ 1-2*h ≤ u i + v i

private theorem flip {m u v h} {P Q : Walk m u v} {i : ℕ} (hi : i < m)
    (hpos : 0 ≤ h) (bp : P.bit i = true) (bq : Q.bit i = false) (hb : 1-2*h ≤ u i+v i)
    (hs : separated h P Q) (hf : Forward P ∨ Forward Q)
    (hr : (Backward P ∨ Backward Q) ∨ |P.p i-Q.p i| ≤ 1-h) :
    P.p i < Q.p i ∧ Q.p (i+1) < P.p (i+1) := by
  have g₀ := lt_abs.mp (hs i (by omega))
  have g₁ := lt_abs.mp (hs (i+1) (by omega))
  have p₀ := P.strip i (by omega)
  have q₀ := Q.strip i (by omega)
  have p₁ := P.strip (i+1) (by omega)
  have q₁ := Q.strip (i+1) (by omega)
  have sp := P.step i hi
  have sq := Q.step i hi
  simp [bp,bq,move] at sp sq
  constructor
  · rcases hf with f | f
    · have H := f i hi; simp [bp] at H; rcases g₀ with g | g <;> linarith
    · have H := f i hi; simp [bq] at H; rcases g₀ with g | g <;> linarith
  · rcases hr with (b | b) | d
    · have H := b i hi; simp [bp] at H; rcases g₁ with g | g <;> linarith
    · have H := b i hi; simp [bq] at H; rcases g₁ with g | g <;> linarith
    · have H := abs_le.mp d; rcases g₁ with g | g <;> linarith

theorem order_identity {m u v h} {P Q : Walk m u v} (hpos : 0 ≤ h)
    (hd : Sizes m u v) (reg : Regular m u v h) (hs : separated h P Q)
    (hf : Forward P ∨ Forward Q)
    (hr : (Backward P ∨ Backward Q) ∨ (∀ k ≤ m, |P.p k-Q.p k| ≤ 1-h)) :
    orderBit (P.p m) (Q.p m) - orderBit (P.p 0) (Q.p 0) =
      upCount h P m - upCount h Q m := by
  suffices H : ∀ k ≤ m, orderBit (P.p k) (Q.p k) - orderBit (P.p 0) (Q.p 0) =
      upCount h P k - upCount h Q k from H m le_rfl
  intro k
  induction k with
  | zero => simp [upCount]
  | succ i ih =>
    intro hi
    have him : i < m := by omega
    have prev := ih (by omega)
    have sp := P.step i him
    have sq := Q.step i him
    have g₀ := lt_abs.mp (hs i (by omega))
    have g₁ := lt_abs.mp (hs (i+1) (by omega))
    have hstep : orderBit (P.p (i+1)) (Q.p (i+1)) - orderBit (P.p i) (Q.p i) =
        (if 2*h < u i+v i ∧ P.bit i = true then 1 else 0) -
        (if 2*h < u i+v i ∧ Q.bit i = true then 1 else 0) := by
      by_cases large : 2*h < u i+v i
      · have hb := (reg i him).resolve_left (not_le.mpr large)
        have hr' := hr.imp_right (fun g => g i (by omega))
        cases bp : P.bit i <;> cases bq : Q.bit i
        · simp [bp,bq,move] at sp sq
          simp [large,orderBit,sp,sq]
        · have hs' : separated h Q P := fun k hk => (abs_sub_comm (Q.p k) (P.p k)) ▸ hs k hk
          have hr'' : (Backward Q ∨ Backward P) ∨ |Q.p i-P.p i| ≤ 1-h := by
            rw [abs_sub_comm]; exact hr'.imp_left Or.symm
          obtain ⟨A,B⟩ := flip him hpos bq bp hb hs' hf.symm hr''
          simp [large,orderBit,A,not_lt.mpr B.le]
        · obtain ⟨A,B⟩ := flip him hpos bp bq hb hs hf hr'
          simp [large,orderBit,B,not_lt.mpr A.le]
        · simp [bp,bq,move] at sp sq
          simp [large,orderBit,sp,sq]
      · simp only [large,false_and,ite_false,sub_self,sub_eq_zero]
        unfold orderBit
        have eqv : P.p (i+1) > Q.p (i+1) ↔ P.p i > Q.p i := by
          have sz := hd i him
          cases bp : P.bit i <;> cases bq : Q.bit i <;>
            simp [bp,bq,move] at sp sq <;> constructor <;> intro H <;>
            rcases g₀ with G | G <;> rcases g₁ with J | J <;> linarith
        simp only [eqv]
    simp only [upCount, Finset.sum_range_succ] at prev ⊢
    omega

end RingLoading
