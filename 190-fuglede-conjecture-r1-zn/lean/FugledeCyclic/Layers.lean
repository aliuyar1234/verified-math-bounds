import FugledeCyclic.Balance

namespace FugledeCyclic
open Finset
variable {N p n m j : ℕ} [NeZero N] [NeZero p] {A B : Finset (ZMod N)}

def layer (A : Finset (ZMod N)) (p j : ℕ) (f : ZMod (p^j) → ZMod p) :=
  A.filter fun x => (↑(x.val / p^j) : ZMod p) = f (red (p^j) x)

omit [NeZero N] [NeZero p] in
theorem layer_subset (A : Finset (ZMod N)) (p j : ℕ) (f : ZMod (p^j) → ZMod p) :
    layer A p j f ⊆ A := filter_subset ..

omit [NeZero N] in
theorem layers_sum (A : Finset (ZMod N)) (f : ZMod (p^j) → ZMod p) (w : ZMod N → ℂ) :
    ∑ t : ZMod p, ∑ x ∈ layer A p j (fun z => f z + t), w x = ∑ x ∈ A, w x := by
  let g := fun x : ZMod N => (↑(x.val / p^j) : ZMod p) - f (red (p^j) x)
  have he (t : ZMod p) : layer A p j (fun z => f z + t) = A.filter (fun x => g x = t) := by
    ext x; simp only [layer,mem_filter,g,sub_eq_iff_eq_add']
  simp only [he]
  exact sum_fiberwise _ g _

omit [NeZero N] in
theorem layers_card (A : Finset (ZMod N)) (f : ZMod (p^j) → ZMod p) :
    ∑ t : ZMod p, (layer A p j (fun z => f z + t)).card = A.card := by
  have hh := layers_sum A f (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  exact_mod_cast hh

def chosen (f : ZMod (p^j) → ZMod p) (b : ZMod (p^j)) : ZMod N :=
  child (p^j) (b.val : ZMod N) (f b)

theorem chosen_red (hd : p^(j+1) ∣ N) (f : ZMod (p^j) → ZMod p) (b : ZMod (p^j)) :
    red (p^j) (chosen (N := N) f b) = b := by
  have hd' := (pow_dvd_pow p (Nat.le_succ j)).trans hd
  rw [chosen,child_red hd',red_cast hd',ZMod.natCast_zmod_val]

theorem layer_fiber (hd : p^(j+1) ∣ N) (f : ZMod (p^j) → ZMod p) (b : ZMod (p^j)) :
    (layer A p j f).filter (fun x => red (p^j) x = b) =
    fiber A (p^(j+1)) (chosen f b) := by
  ext x
  simp only [layer,fiber,mem_filter,and_assoc]
  refine and_congr_right fun _ => ?_
  have hh : red (p^(j+1)) x = red (p^(j+1)) (chosen (N := N) f b) ↔
      x.val % (p^j*p) = b.val + p^j*(f b).val := by
    have hl := Nat.mul_le_mul_left (p^j) (f b).val_lt
    rw [Nat.mul_succ] at hl
    have hb := b.val_lt
    have hlt : b.val + p^j*(f b).val < p^j*p := by omega
    rw [chosen, child, ← Nat.cast_add,red_cast hd, red, ZMod.natCast_eq_natCast_iff,
      Nat.ModEq,pow_succ,Nat.mod_eq_of_lt hlt]
  rw [hh]
  constructor
  · rintro ⟨hg,hb⟩
    rw [hb] at hg
    have h₁ := congrArg ZMod.val hb
    have h₂ := congrArg ZMod.val hg
    rw [red,ZMod.val_natCast] at h₁
    rw [ZMod.val_natCast] at h₂
    exact (Nat.mod_add_div (x.val % (p^j*p)) (p^j)).symm.trans (by
      rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,h₁,h₂])
  · intro h
    have hb : red (p^j) x = b := by
      apply ZMod.val_injective
      rw [red,ZMod.val_natCast,← Nat.mod_mul_right_mod x.val (p^j) p,h,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b.val_lt]
    refine ⟨?_,hb⟩
    apply ZMod.val_injective
    rw [hb,ZMod.val_natCast,← Nat.mod_mul_right_div_self,h,Nat.add_mul_div_left _
      _ (pow_pos (NeZero.pos _) _),Nat.div_eq_of_lt b.val_lt,zero_add]

theorem layer_sum (hd : p^(j+1) ∣ N) (f : ZMod (p^j) → ZMod p) (w : ZMod N → ℂ) :
    ∑ b : ZMod (p^j), ∑ a ∈ fiber A (p^(j+1)) (chosen f b), w a =
      ∑ a ∈ layer A p j f, w a := by
  simp only [← layer_fiber hd]
  exact sum_fiberwise _ _ _

theorem fiber_total (hd : p^(j+1) ∣ N) (f : ZMod (p^j) → ZMod p) (w : ZMod N → ℂ) :
    ∑ b : ZMod (p^j), ∑ a ∈ fiber A (p^j) (chosen f b), w a = ∑ a ∈ A, w a := by
  simp only [fiber,chosen_red hd]
  exact sum_fiberwise _ _ _

theorem layer_card (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m)
    (hj : j+1 ∈ pureZeroLevels N p n A) (f : ZMod (p^j) → ZMod p) :
    p * (layer A p j f).card = A.card := by
  have hd : p^(j+1) ∣ N := by
    rw [he]; exact dvd_mul_of_dvd_right
      (pow_dvd_pow _ (mem_Icc.mp (pureZeroLevels_subset p n A hj)).2) _
  have h₁ := layer_sum (A := A) hd f (fun _ => 1)
  have h₂ := fiber_total (A := A) hd f (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h₁ h₂
  have hh : (p : ℂ) * (layer A p j f).card = A.card := by
    rw [← h₁,← h₂,mul_sum]
    simp only [balanced_card hp he hm hj,Nat.cast_mul]
  exact_mod_cast hh

end FugledeCyclic
