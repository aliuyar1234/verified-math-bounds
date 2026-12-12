import FugledeCyclic.ProductComplement

namespace FugledeCyclic
open Finset
variable {N M p n q a m s t r : ℕ} [NeZero N] [NeZero M] {A B : Finset (ZMod N)}

omit [NeZero N] in
theorem Shape.swap (h : Shape p n q a s A B) : Shape q a p n s A B := by
  refine ⟨?_,fun x hx y hy hs hq hp => h.2 _ hx _ hy hs hp hq⟩
  rw [h.1,mul_comm (p^_) (q^_)]

omit [NeZero N] in
theorem Keep.red_map {J : Finset ℕ} {x y : ZMod N}
    (hd : p^n ∣ M) (hj : J ⊆ Icc 1 n) (h : Keep p n J x y) :
    Keep p n J (red M x) (red M y) := by
  intro i hi
  obtain ⟨h1,h2⟩ := mem_Icc.mp (hj hi)
  have hc : p^(n-i+1) ∣ M := (pow_dvd_pow _ (by omega : n-i+1 ≤ n)).trans hd
  have hc' : p^(n-i) ∣ M := (pow_dvd_pow _ (Nat.le_succ _)).trans hc
  have hp : p^n ≠ 0 := fun h => by rw [h,zero_dvd_iff] at hd; exact NeZero.ne M hd
  have : NeZero p := ⟨fun h => hp (by rw [h,zero_pow (by omega : n ≠ 0)])⟩
  rw [red_red hc',red_red hc',red_red hc,red_red hc]
  exact h i hi

theorem Shape.lift (he : N = r*M) (hp : p^n ∣ M) (hq : q^a ∣ M) (hs : s ∣ M)
    (hh : Projects M A B) (h : Shape p n q a s (A.image (red M)) (B.image (red M))) :
    Shape p n q a s A B := by
  have : NeZero s := ⟨fun e => by rw [e,zero_dvd_iff] at hs; exact NeZero.ne M hs⟩
  unfold Shape at h
  rw [red_levels he hp hh.2.1,red_levels he hq hh.2.1,card_image_of_injOn hh.1] at h
  refine ⟨h.1,fun x hx y hy hxy h₁ h₂ => hh.1 hx hy ?_⟩
  exact h.2 _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
    (by rw [red_red hs,red_red hs,hxy])
    (h₁.red_map hp (pureZeroLevels_subset ..)) (h₂.red_map hq (pureZeroLevels_subset ..))

theorem separatedA (hp : p.Prime) (he : N = p^n*m)
    (hm : Squarefree m) (hc : p.Coprime m) (h : IsSpectralPair N A B) :
    Separated p n (Nat.gcd A.card m) (pureZeroLevels N p n B) A := by
  let s := Nat.gcd A.card m
  let t := m/s
  have hs : s*t = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hm' : Squarefree (s*t) := hs.symm ▸ hm
  have hc' : p.Coprime (s*t) := hs.symm ▸ hc
  have hst := Nat.coprime_of_squarefree_mul hm'
  have ht := ((Nat.squarefree_mul hst).mp hm').2
  exact separationB hp (show N = p^n*s*t by rw [mul_assoc,hs,he]) hc' hst
    (two_part_lt hp ht (Nat.coprime_mul_iff_right.mp hc').2) (h.size_formula hp he hm hc) h

theorem Shape.drop_left (hp : p.Prime) (hp2 : 2 < p) (hq : q.Prime)
    (he : N = p^n*(q^a*m)) (hm : Squarefree m) (hpc : p.Coprime (q^a*m))
    (hqc : q.Coprime m) (hk : ¬p ∣ A.card) (h : IsSpectralPair N A B) :
    Shape p n q a (Nat.gcd A.card m) A B := by
  have : NeZero (q^a*m) := ⟨right_ne_zero_of_mul (he ▸ NeZero.ne N : p^n*(q^a*m) ≠ 0)⟩
  have ho : ¬2 ∣ p^n := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow hd)
    omega
  have hh := project_odd (he.trans (mul_comm ..)) (hpc.pow_left n).symm ho
    ((hp.coprime_iff_not_dvd.mpr hk).pow_left n) h
  have hd : q^a ∣ q^a*m := dvd_mul_right ..
  have hcard := hh.2.2.size_formula hq rfl hm hqc
  have hs := separatedA hq rfl hm hqc hh.2.2
  rw [red_levels he hd hh.2.1,card_image_of_injOn hh.1] at hcard hs
  have hl := pureZeroLevels_card_le hp (show p^n ∣ N from ⟨_,he⟩) h.symm.1
  rw [← h.2.1,padicValNat.eq_zero_of_not_dvd hk] at hl
  refine ⟨by rw [Nat.eq_zero_of_le_zero hl,pow_zero,one_mul]; exact hcard,?_⟩
  intro x hx y hy heq _ hkeep
  have hsd : Nat.gcd A.card m ∣ q^a*m := dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _
  have : NeZero (Nat.gcd A.card m) := ⟨(Nat.gcd_pos_of_pos_left _ (card_pos.mpr h.1)).ne'⟩
  apply hh.1 hx hy
  by_contra hn
  obtain ⟨i,hi,hlo,hne⟩ := hs _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) hn
    ((red_eq_iff ..).mp (by rw [red_red hsd,red_red hsd,heq]))
  have hhi := (red_eq_iff ..).mp
    (hkeep.red_map hd (pureZeroLevels_subset ..) i hi ((red_eq_iff ..).mpr hlo))
  rw [pow_succ] at hhi
  apply hne
  unfold dig
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (red (q^a*m) y).val]
  exact congrArg (· / q^(a-i)) hhi

end FugledeCyclic
