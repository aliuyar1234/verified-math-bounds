import FugledeCyclic.Cyclotomic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

noncomputable section
namespace FugledeCyclic
open Finset
variable {N p k : ℕ} [NeZero N] {ι : Type} [Fintype ι]

abbrev charRing (N : ℕ) [NeZero N] : Subalgebra ℤ ℂ :=
  Algebra.adjoin ℤ {ZMod.stdAddChar (1 : ZMod N)}

theorem char_mem (x y : ZMod N) : charPair N x y ∈ charRing N := by
  have h : ZMod.stdAddChar (1 : ZMod N) ∈ charRing N :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  rw [charPair_std]
  simpa only [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    using (charRing N).pow_mem h (x*y).val

theorem charRing_separated (hp : 1 < p) (x : charRing N)
    (h : ∀ l : ℕ, (p : charRing N)^l ∣ x) : x = 0 := by
  have hi := (std_primitive (1 : ZMod N)).isIntegral (addOrderOf_pos _)
  let b := (Algebra.adjoin.powerBasis' hi).basis
  apply b.repr.injective
  rw [map_zero]
  ext i
  change b.repr x i = 0
  by_contra hn
  let l := (b.repr x i).natAbs
  obtain ⟨y,hy⟩ := h l
  have he : x = ((p : ℤ)^l) • y := by simpa [zsmul_eq_mul] using hy
  have hd : (p : ℤ)^l ∣ b.repr x i := by
    refine ⟨b.repr y i, ?_⟩
    rw [he,map_smul,Finsupp.smul_apply,smul_eq_mul]
  have hl : p^l ∣ l := by
    simpa [l] using Int.natAbs_dvd_natAbs.mpr hd
  exact (Nat.lt_pow_self hp : l < p^l).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hl)

theorem gram_descent (hp : p.Prime) (hp2 : 2 < p) (hk : ¬p ∣ k)
    (E : ι → ι → ℂ) (hm : ∀ i j, E i j ∈ charRing N)
    (he : ∀ i j, E i j = 0 ∨
      (k : ℂ) * (p - 2 : ℂ) * E i j = p * ∑ a, E i a * E a j) :
    ∀ i j, E i j = 0 := by
  let F : ι → ι → charRing N := fun i j => ⟨E i j,hm i j⟩
  have hcop : p.Coprime (k * (p-2)) := by
    rw [Nat.coprime_mul_iff_right, hp.coprime_iff_not_dvd, hp.coprime_iff_not_dvd]
    exact ⟨hk,fun h => by have := Nat.le_of_dvd (by omega : 0 < p-2) h; omega⟩
  have hdiv (l : ℕ) : ∀ i j, (p : charRing N)^l ∣ F i j := by
    induction l with
    | zero => simp
    | succ l ih =>
      intro i j
      rcases he i j with hz|hh
      · have : F i j = 0 := Subtype.ext hz
        rw [this]; exact dvd_zero _
      have h' : (↑(k*(p-2)) : charRing N) * F i j =
          p * ∑ a, F i a * F a j := by
        apply Subtype.ext
        norm_num [F, Nat.cast_sub hp2.le]; exact hh
      have hc : IsCoprime ((p : charRing N)^(l+1)) (↑(k*(p-2)) : charRing N) := by
        simpa using ((hcop.pow_left (l+1)).isCoprime.map (Int.castRingHom (charRing N)))
      apply hc.dvd_of_dvd_mul_left
      rw [h',pow_succ']
      exact mul_dvd_mul (dvd_refl _) (Finset.dvd_sum fun a _ => dvd_mul_of_dvd_left (ih i a) _)
  intro i j
  exact congrArg Subtype.val (charRing_separated hp.one_lt (F i j) (fun l => hdiv l i j))

end FugledeCyclic
