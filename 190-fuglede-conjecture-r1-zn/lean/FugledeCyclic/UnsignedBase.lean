import FugledeCyclic.Unsigned

namespace FugledeCyclic
open Finset
variable {N s a p n m j : ℕ} [NeZero N] [NeZero s] {A B : Finset (ZMod N)}

omit [NeZero N] in
theorem periods_exist (A : Finset (ZMod N)) (f : ZMod N → ZMod s)
    (hi : Set.InjOn f ↑A) (hu : A.image f = univ) (g : ZMod N → ZMod N) :
    ∃ L : AddSubgroup (ZMod s), ∀ u, u ∈ L ↔
      ∀ x ∈ A, ∀ y ∈ A, f x - f y = u → g x = g y := by
  let L : AddSubgroup (ZMod s) := {
    carrier := {u | ∀ x ∈ A, ∀ y ∈ A, f x - f y = u → g x = g y}
    zero_mem' := by
      intro x hx y hy he
      exact congrArg g (hi hx hy (sub_eq_zero.mp he))
    add_mem' := by
      intro u v h₁ h₂ x hx y hy he
      obtain ⟨z,hz,hfz⟩ := mem_image.mp (show f x-u ∈ A.image f by rw [hu]; exact mem_univ _)
      refine (h₁ x hx z hz (by rw [hfz]; abel)).trans (h₂ z hz y hy ?_)
      rw [hfz]; linear_combination he
    neg_mem' := by
      intro u h x hx y hy he
      exact (h y hy x hx (by rw [← neg_sub,he,neg_neg])).symm }
  exact ⟨L,fun _ => Iff.rfl⟩

theorem unsigned_fiber (hp : p.Prime) (hp2 : 2 < p)
    (he : N = m*p^n) (hm : p.Coprime m) (he' : m = s*2^a)
    (hs : ¬2 ∣ s) (ha : 0 < a) (hk : A.card = s) (h : IsSpectralPair N A B)
    {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : p^j • (m • (x-y)) ≠ 0) (b : ZMod N) :
    ∑ z ∈ fiber B (p^(j+1)) b, charPair s (red s z) (red s (x-y)) = 0 := by
  have : NeZero m := ⟨left_ne_zero_of_mul (he ▸ NeZero.ne N : m*p^n ≠ 0)⟩
  have hs' : s ∣ m := ⟨_,he'⟩
  have hd := hs'.trans (show m ∣ N from ⟨_,he⟩)
  have hc := hm.of_dvd_right hs'
  have hn : N = s*(2^a*p^n) := by rw [he,he',mul_assoc]
  have hsc := ((Nat.prime_two.coprime_iff_not_dvd.mpr hs).symm.pow_right a).mul_right
    (hc.symm.pow_right n)
  have hi := h.inj_coprime hn hsc (by rw [hk]; exact hsc.symm)
  have hu : A.image (red s) = univ := eq_univ_of_card _
    (by rw [card_image_of_injOn hi,hk,ZMod.card])
  have hi' := h.symm.inj_coprime hn hsc (by rw [← h.2.1,hk]; exact hsc.symm)
  obtain ⟨L,hL⟩ := periods_exist A (red s) hi hu (fun x => p^j • (m • x))
  have hnot : red s (x-y) ∉ L := by
    intro hh
    have hh' := (hL _).mp hh x hx y hy (red_sub hd x y).symm
    exact hxy (by rw [smul_sub,smul_sub,hh',sub_self])
  let C := fiber B (p^(j+1)) b
  have hsub : C ⊆ B := filter_subset ..
  have hsub' : Set.InjOn (red (N := N) s) ↑C := hi'.mono (by exact_mod_cast hsub)
  have hsub'' : Set.InjOn (red (N := N) m) ↑C := by
    intro a ha b hb heq
    apply hsub' ha hb
    rw [← red_red hs' a,← red_red hs' b,heq]
  rw [← sum_image (f := fun z => charPair s z (red s (x-y))) hsub']
  apply binary_vanish hs _ L _ hnot
  intro u hne
  rw [hL] at hne
  push Not at hne
  obtain ⟨v,hv,w,hw,hvw,hne⟩ := hne
  have hvw' : red s (v-w) = u := (red_sub hd ..).trans hvw
  have hx' : p^j • (m • (v-w)) ≠ 0 := by rwa [smul_sub,smul_sub,ne_eq,sub_eq_zero]
  have hh := restricted_vanish hp hp2 he hm h (by rw [hk]; exact hp.coprime_iff_not_dvd.mp hc)
    hv hw hx' b
  have ht : ∑ z ∈ C.image (red m), charPair m z (red m (v-w)) = 0 := by
    rw [sum_image hsub'']
    simpa only [C,charPair_red (he.trans (mul_comm ..))] using hh
  have htw := twice_mask he' hs ha ht
  rw [sum_image hsub''] at htw
  simp only [red_red hs',hvw'] at htw
  rw [sum_image hsub']
  exact htw

end FugledeCyclic
