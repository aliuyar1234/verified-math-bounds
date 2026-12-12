import FugledeCyclic.Descent

namespace FugledeCyclic
open Finset
variable {s : ℕ} [NeZero s]

def Twice (s : ℕ) [NeZero s] (z : ℂ) : Prop := ∃ w ∈ charRing s, z = 2*w

theorem Twice.zero (s : ℕ) [NeZero s] : Twice s 0 := ⟨0,zero_mem _,by ring⟩

theorem Twice.sum {ι : Type} (S : Finset ι) {f : ι → ℂ}
    (h : ∀ i, Twice s (f i)) : Twice s (∑ i ∈ S, f i) := by
  unfold Twice at h
  choose w hw he using h
  exact ⟨∑ i ∈ S, w i,Subalgebra.sum_mem _ (fun i _ => hw i),by simp only [he,mul_sum]⟩

theorem Twice.mul {x y : ℂ} (h : Twice s x) (hy : y ∈ charRing s) : Twice s (x*y) := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨w*y,mul_mem hw hy,mul_assoc ..⟩

theorem not_twice_odd (hs : ¬2 ∣ s) : ¬Twice s (s : ℂ) := by
  rintro ⟨w,hw,he⟩
  have hd : (2 : charRing s) ∣ (s : charRing s) := by
    refine ⟨⟨w,hw⟩,Subtype.ext ?_⟩
    norm_num; exact he
  have hc : IsCoprime (2 : charRing s) (s : charRing s) := by
    simpa using ((Nat.prime_two.coprime_iff_not_dvd.mpr hs).isCoprime.map
      (Int.castRingHom (charRing s)))
  have hh : (2 : charRing s) ∣ 1 := hc.dvd_of_dvd_mul_left (by simpa)
  have heq : (1 : charRing s) = 0 := charRing_separated (by decide : 1 < 2) _
    (fun l => by simpa using pow_dvd_pow_of_dvd hh l)
  exact one_ne_zero heq

theorem mask_inversion (U : Finset (ZMod s)) (x : ZMod s) :
    ∑ y : ZMod s, (∑ z ∈ U, charPair s z y) * charPair s (-x) y =
      if x ∈ U then (s : ℂ) else 0 := by
  simp only [sum_mul]
  rw [sum_comm]
  have hh (z : ZMod s) : ∑ y : ZMod s, charPair s z y * charPair s (-x) y =
      if x = z then (s : ℂ) else 0 := by
    have he (y : ZMod s) : charPair s z y * charPair s (-x) y = charPair s y (z-x) := by
      rw [charPair_comm z,charPair_comm (-x),← charPair_add,sub_eq_add_neg]
    simp only [he]
    by_cases h : x = z
    · subst z; simp [ZMod.card]
    · rw [charPair_sum _ (sub_ne_zero.mpr (Ne.symm h))]; simp [h]
  simp only [hh]
  exact sum_ite_eq _ _ (fun _ => (s : ℂ))

theorem annihilator_witness (L : AddSubgroup (ZMod s)) {u : ZMod s} (hu : u ∉ L) :
    ∃ z, (∀ l ∈ L, charPair s z l = 1) ∧ charPair s z u ≠ 1 := by
  classical
  by_contra! h
  let U := (L : Set (ZMod s)).toFinset
  have hsum (z : ZMod s) :
      (∑ l ∈ U, charPair s l z) * charPair s (-u) z = ∑ l ∈ U, charPair s l z := by
    by_cases hh : ∀ l ∈ L, charPair s z l = 1
    · have h₁ := h z hh
      have h₂ : charPair s (-u) z = 1 := by
        rw [charPair_comm,← zero_sub,charPair_sub,h₁,charPair_zero,star_one,mul_one]
      rw [h₂,mul_one]
    · push Not at hh
      obtain ⟨l,hl,hne⟩ := hh
      have he : ∑ l ∈ U, charPair s l z = 0 := by
        have hf : (∑ t ∈ U, charPair s t z) * charPair s z l = ∑ t ∈ U, charPair s t z := by
          rw [sum_mul]
          apply sum_bij' (fun t _ => t+l) (fun t _ => t-l)
          · intro t ht
            change t ∈ (L : Set (ZMod s)).toFinset at ht
            simp only [Set.mem_toFinset,SetLike.mem_coe] at ht
            exact Set.mem_toFinset.mpr (L.add_mem ht hl)
          · intro t ht
            change t ∈ (L : Set (ZMod s)).toFinset at ht
            simp only [Set.mem_toFinset,SetLike.mem_coe] at ht
            exact Set.mem_toFinset.mpr (L.sub_mem ht hl)
          · intro t _; simp
          · intro t _; simp
          · intro t _
            rw [charPair_comm t z,charPair_comm (t+l) z,charPair_add]
        exact (mul_eq_zero.mp (by rw [mul_sub,hf,mul_one,sub_self] :
          (∑ t ∈ U, charPair s t z) * (charPair s z l - 1) = 0)).resolve_right
          (sub_ne_zero.mpr hne)
      rw [he,zero_mul]
  have h₁ := mask_inversion U u
  have h₂ := mask_inversion U 0
  rw [show (if u ∈ U then (s : ℂ) else 0) = 0 by simp [U,hu]] at h₁
  simp only [hsum] at h₁
  have hzero (y : ZMod s) : charPair s (-0) y = 1 := by rw [neg_zero,charPair_comm,charPair_zero]
  have hu0 : 0 ∈ U := by simp [U]
  simp only [hzero,mul_one,hu0,↓reduceIte] at h₂
  exact (Nat.cast_ne_zero.mpr (NeZero.ne s) : (s : ℂ) ≠ 0) (h₂.symm.trans h₁)

/-- Fourier coefficients of a binary mask on an odd cyclic group.
Divisibility outside a subgroup forces actual vanishing there. -/
theorem binary_vanish (hs : ¬2 ∣ s) (U : Finset (ZMod s)) (L : AddSubgroup (ZMod s))
    (h : ∀ u ∉ L, Twice s (∑ a ∈ U, charPair s a u)) {u : ZMod s} (hu : u ∉ L) :
    ∑ a ∈ U, charPair s a u = 0 := by
  obtain ⟨z,hz,hne⟩ := annihilator_witness L hu
  have hmem (x : ZMod s) (hx : x ∈ U) : x+z ∈ U := by
    by_contra hn
    apply not_twice_odd hs
    have he : (s : ℂ) = ∑ y : ZMod s, (∑ a ∈ U, charPair s a y) *
        (charPair s (-x) y - charPair s (-(x+z)) y) := by
      simp only [mul_sub,sum_sub_distrib,mask_inversion,hx,hn,↓reduceIte,sub_zero]
    rw [he]
    apply Twice.sum
    intro y
    by_cases hy : y ∈ L
    · have hh : charPair s (-(x+z)) y = charPair s (-x) y := by
        rw [charPair_comm,neg_add,← zero_sub z,charPair_add,charPair_sub,charPair_zero,
          charPair_comm y z,hz y hy,star_one,one_mul,mul_one,charPair_comm]
      rw [hh,sub_self,mul_zero]
      exact Twice.zero _
    · exact (h y hy).mul (sub_mem (char_mem _ _) (char_mem _ _))
  have hs' : U.image (· + z) = U := eq_of_subset_of_card_le
    (image_subset_iff.mpr hmem) (by rw [card_image_of_injective _ (add_left_injective z)])
  have he : (∑ a ∈ U, charPair s a u) * charPair s z u = ∑ a ∈ U, charPair s a u := by
    conv_rhs => rw [← hs',sum_image (add_left_injective z).injOn]
    rw [sum_mul]
    exact sum_congr rfl fun a _ => by simp only [charPair_std,add_mul,AddChar.map_add_eq_mul]
  exact (mul_eq_zero.mp (by rw [mul_sub,he,mul_one,sub_self] :
    (∑ a ∈ U, charPair s a u) * (charPair s z u - 1) = 0)).resolve_right (sub_ne_zero.mpr hne)

end FugledeCyclic
