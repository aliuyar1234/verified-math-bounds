import FugledeCyclic.Partition
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra

namespace FugledeCyclic
open Finset
variable {N : ℕ} [NeZero N] {A D : Finset (ZMod N)}
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Frobenius in the finite group algebra. Surjectivity suffices, since the
original unique-sum map already fixes the size of the domain. -/
theorem prime_dilation {p : ℕ} (hp : p.Prime) (hd : ¬p ∣ Fintype.card κ)
    (u : ι → ZMod N) (v : κ → ZMod N)
    (h : Function.Bijective (fun z : ι × κ => u z.1 + v z.2)) :
    Function.Bijective (fun z : ι × κ => u z.1 + p • v z.2) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (AddMonoidAlgebra (ZMod p) (ZMod N)) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) (ZMod N))).injective p
  let e : ZMod N → (AddMonoidAlgebra (ZMod p) (ZMod N)) := fun x => AddMonoidAlgebra.single x 1
  let T := ∑ x, e x
  let U := ∑ i, e (u i)
  let V := ∑ j, e (v j)
  have em (x y : ZMod N) : e x * e y = e (x+y) := by
    simp [e, AddMonoidAlgebra.single_mul_single]
  have conv (w : κ → ZMod N) : U * (∑ j, e (w j)) =
      ∑ z : ι × κ, e (u z.1 + w z.2) := by
    simp only [U, Fintype.sum_prod_type, sum_mul, mul_sum, em]
    rw [sum_comm]
  have hv : U * V = T := by
    rw [show V = _ from rfl, conv v]
    exact Fintype.sum_equiv (Equiv.ofBijective _ h) _ e fun _ => rfl
  have ht (x : ZMod N) : e x * T = T := by
    unfold T
    simp only [mul_sum, em]
    exact Fintype.sum_equiv (Equiv.addLeft x) _ e fun _ => rfl
  have hi (k : ℕ) : V ^ k * T = (Fintype.card κ ^ k) • T := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm]
      have hvt : V * T = Fintype.card κ • T := by
        simp only [V, sum_mul, ht, sum_const, card_univ]
      rw [hvt, smul_smul, pow_succ]
  have hf : (∑ j, e (p • v j)) = V ^ p := by
    unfold V
    rw [sum_pow_char p]
    simp [e, AddMonoidAlgebra.single_pow]
  have hsum : (∑ z : ι × κ, e (u z.1 + p • v z.2)) = (Fintype.card κ ^ (p-1)) • T := by
    rw [← conv (fun j => p • v j), hf, ← hi, ← hv]
    have hh : V ^ p = V ^ (p-1) * V :=
      (congrArg (fun k : ℕ => V ^ k) (Nat.sub_add_cancel hp.one_le).symm).trans (pow_succ _ _)
    rw [hh]
    ac_rfl
  refine (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨?_, Fintype.card_congr (Equiv.ofBijective _ h)⟩
  intro g
  by_contra hg
  have hne (z : ι × κ) : u z.1 + p • v z.2 ≠ g := fun hz => hg ⟨z,hz⟩
  have hc := congrArg (fun r : (AddMonoidAlgebra (ZMod p) (ZMod N)) => r.coeff g) hsum
  have hz : (Fintype.card κ : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp hd
  simp only [T, e, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul_apply,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hne, ↓reduceIte] at hc
  simp [nsmul_eq_mul] at hc
  exact pow_ne_zero (p-1) hz hc.symm

theorem dilation (u : ι → ZMod N) {r : ℕ} (hr : 0 < r)
    (hd : r.Coprime (Fintype.card κ)) (v : κ → ZMod N)
    (h : Function.Bijective (fun z : ι × κ => u z.1 + v z.2)) :
    Function.Bijective (fun z : ι × κ => u z.1 + r • v z.2) := by
  induction r using Nat.recOnMul generalizing v with
  | zero => omega
  | one => simpa only [one_smul] using h
  | prime p hp => exact prime_dilation hp (hp.coprime_iff_not_dvd.mp hd) u v h
  | mul a b ha hb =>
    obtain ⟨ha',hb'⟩ := Nat.coprime_mul_iff_left.mp hd
    simp only [mul_smul]
    exact ha (Nat.pos_of_mul_pos_right hr) ha' (fun j => b • v j) (hb (Nat.pos_of_mul_pos_left hr) hb' v h)

theorem TilesWith.vanish_dilate (h : TilesWith N A D) {r : ℕ} (hr : 0 < r)
    (hd : r.Coprime D.card) (y : ZMod N) (hy : y ≠ 0) :
    (∑ x ∈ A, charPair N x y) = 0 ∨ (∑ x ∈ D, charPair N x (r • y)) = 0 := by
  have hb := dilation (fun a : A => a.val) hr (κ := ↥D) (by simpa using hd)
    (fun d : D => d.val) h.bijective
  apply mul_eq_zero.mp
  rw [← charPair_sum y hy, ← Fintype.sum_equiv (Equiv.ofBijective _ hb)
    (fun z : A × D => charPair N (z.1.val + r • z.2.val) y) (fun x => charPair N x y)
    (fun _ => rfl), Fintype.sum_prod_type, ← sum_coe_sort A, ← sum_coe_sort D, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [charPair_std, add_mul, AddChar.map_add_eq_mul, smul_mul_assoc, mul_smul_comm]

end FugledeCyclic
