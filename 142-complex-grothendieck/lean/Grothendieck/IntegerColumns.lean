import Grothendieck.RadialColumns

namespace Grothendieck.Radial

private def imul (p : ℤ) (x : GridBox) : GridBox :=
  if 0≤p then ⟨p*x.lower,p*x.upper⟩ else ⟨p*x.upper,p*x.lower⟩

private theorem imul_contains (p : ℤ) {g : ℕ} {x : ℝ} {a : GridBox} (h : a.Contains g x) :
    (imul p a).Contains g ((p:ℝ)*x) := by
  have hh := GridBox.scale_contains h p 1 (by decide)
  by_cases hp : 0≤p <;> simpa [GridBox.scale,imul,hp] using hh

private def idiv (p : ℕ) (x : GridBox) : GridBox := ⟨x.lower/p,-((-x.upper)/p)⟩

private theorem idiv_contains (p : ℕ) (hp : 0<p) {g : ℕ} {x : ℝ} {a : GridBox} (h : a.Contains g x) :
    (idiv p a).Contains g (x/p) := by
  have hh := GridBox.scale_contains h 1 p (by exact_mod_cast hp)
  simpa [idiv,GridBox.scale,div_eq_mul_inv,mul_comm] using hh

private def ivalue (r2 unit2 Q u m : ℕ) (x y : GridBox) : GridBox :=
  idiv Q ((imul ((r2:ℤ)-(2*u+m+1)*unit2) x).sub (imul ((u+m:ℕ)*unit2) y))

private def icell (a2 b2 unit2 Q u m : ℕ) (L R I : GridBox) : GridBox :=
  idiv (2*Q) (((imul (2*a2) L).sub (imul (2*b2) R)).sub (imul ((2*u+m:ℕ)*unit2) I))

def integerUpdate (a2 b2 unit2 u m : ℕ) (t : State) : State :=
  let Q := (u+1)*unit2
  ⟨t.left,t.right,ivalue a2 unit2 Q u m t.left t.previousLeft,
    ivalue b2 unit2 Q u m t.right t.previousRight,icell a2 b2 unit2 Q u m t.left t.right t.interval⟩

def State.Valid (a b : ℝ) (g u m : ℕ) (t : State) : Prop :=
  t.left.Contains g (value a u m) ∧ t.right.Contains g (value b u m) ∧
  t.interval.Contains g (cell a b u m) ∧ t.previousLeft.Contains g (previous a u m) ∧
  t.previousRight.Contains g (previous b u m)

theorem integerUpdate_valid (a b unit g u m : ℕ) (hu : 0<unit) {t : State}
    (ht : t.Valid ((a:ℝ)/unit) ((b:ℝ)/unit) g u m) :
    (integerUpdate (a^2) (b^2) (unit^2) u m t).Valid ((a:ℝ)/unit) ((b:ℝ)/unit) g (u+1) m := by
  obtain ⟨hl,hr,hi,hpl,hpr⟩ := ht
  have hq : 0<(u+1)*unit^2 := Nat.mul_pos (Nat.succ_pos _) (pow_pos hu _)
  have hunit : (unit:ℝ)≠0 := by exact_mod_cast hu.ne'
  have uu : ((u:ℝ)+1)≠0 := by positivity
  have step (r : ℕ) {x y : GridBox} (hv : x.Contains g (value ((r:ℝ)/unit) u m))
      (hw : y.Contains g (previous ((r:ℝ)/unit) u m)) :
      (ivalue (r^2) (unit^2) ((u+1)*unit^2) u m x y).Contains g (value ((r:ℝ)/unit) (u+1) m) := by
    have hh := idiv_contains _ hq (GridBox.sub_contains (imul_contains ((r^2:ℕ)-(2*u+m+1)*(unit^2:ℕ):ℤ) hv)
      (imul_contains ((u+m:ℕ)*(unit^2:ℕ)) hw))
    convert! hh using 1
    push_cast
    have he := next_value ((r:ℝ)/unit) u m
    field_simp [hunit] at he ⊢
    linear_combination he
  refine ⟨step a hl hpl,step b hr hpr,?_,?_,?_⟩
  · have hh := idiv_contains _ (Nat.mul_pos (by decide : 0<2) hq) (GridBox.sub_contains
      (GridBox.sub_contains (imul_contains (2*(a^2:ℕ)) hl) (imul_contains (2*(b^2:ℕ)) hr))
      (imul_contains ((2*u+m:ℕ)*(unit^2:ℕ)) hi))
    convert! hh using 1
    push_cast
    have he := cell_raise ((a:ℝ)/unit) ((b:ℝ)/unit) u m
    field_simp [hunit] at he ⊢
    linear_combination he
  · simpa only [integerUpdate,previous,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] using hl
  · simpa only [integerUpdate,previous,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] using hr

def fastCheckFrom (g a2 b2 unit2 m : ℕ) : ℕ → ℕ → ℕ → State → Bool
  | _,0,_,_ => true
  | u,count+1,word,t =>
    decide (fits t.interval g shortGrid (orderScale u m) (columnDigit word 0)) &&
    fastCheckFrom g a2 b2 unit2 m (u+1) count (word >>> digitBits) (integerUpdate a2 b2 unit2 u m t)

theorem fastCheck_correct (a b unit g m u count word : ℕ) {t : State} (hunit : 0<unit) (hg : 0<g)
    (ht : t.Valid ((a:ℝ)/unit) ((b:ℝ)/unit) g u m)
    (hc : fastCheckFrom g (a^2) (b^2) (unit^2) m u count word t=true) {j : ℕ} (hj : j<count) :
    (GridBox.mk (columnDigit word j-1) (columnDigit word j+2)).Contains shortGrid
      (cell ((a:ℝ)/unit) ((b:ℝ)/unit) (u+j) m/(orderScale (u+j) m:ℝ)) := by
  induction count generalizing u word t j with
  | zero => omega
  | succ n ih =>
    simp only [fastCheckFrom,Bool.and_eq_true,decide_eq_true_eq] at hc
    cases j with
    | zero =>
      rw [Nat.add_zero]
      exact fits_contains ht.2.2.1 hg (by unfold orderScale; positivity) hc.1
    | succ j =>
      have hh := ih (u+1) (word >>> digitBits) (integerUpdate_valid a b unit g u m hunit ht) hc.2 (by omega : j<n)
      have hd : columnDigit (word >>> digitBits) j=columnDigit word (j+1) := by
        simp only [columnDigit,← Nat.shiftRight_add]
        rw [Nat.mul_add,Nat.mul_one,Nat.add_comm digitBits]
      simpa only [hd,Nat.add_right_comm u 1 j,Nat.add_assoc] using hh

end Grothendieck.Radial
