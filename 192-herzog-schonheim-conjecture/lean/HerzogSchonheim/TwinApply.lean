module

public import HerzogSchonheim.TwinChecks
import Mathlib.Tactic.NormNum

/-! # Certifying a family from its two projections -/

public section
namespace HerzogSchonheim.Exponents.Twin
open Finset
open scoped Classical
variable {n a b m : ℕ} {D : Finset ℕ} {L R M U : List ℕ} (W : Twin n a b D)
include W

private theorem base {d : ℕ} (hd : d ∈ D) (hs : Smooth235 d) (ht : Branches m R L)
    (hl : m ≤ d) (hr : ByList R d) : ∃ i ∈ L, Implies (theta n) d i := by
  obtain ⟨i,hi,h⟩ := hr
  exact branch_sound (ht i hi).1 (ht i hi).2 (fun p hp h => by simpa using hs p hp h)
    hl (by simp) (W.positive hd) h

private theorem basic_layers (hL : Branches m R L) (hu : Layer U)
    (hm : ∀ d ∈ D, m ≤ d) (hR : ∀ d ∈ D, Smooth235 d → ByList R d)
    (hU : ∀ d ∈ D, ByList U d) : Layered n a b D L U U [] := by
  intro d hd
  obtain ⟨i,hi,h⟩ := hU _ hd
  by_cases ha : a ∣ d
  · exact .inr (.inl ⟨i,hi,(coprime W.pa W.lo (hu.2 i hi)).mul_dvd_of_dvd_of_dvd h ha⟩)
  by_cases hb : b ∣ d
  · exact .inr (.inr (.inl ⟨i,hi,(coprime W.pb (W.lo.trans W.lt.le) (hu.2 i hi)).mul_dvd_of_dvd_of_dvd h hb⟩))
  have hs := W.smooth (W.div _ hd) ha hb
  exact .inl (W.base hd hs hL (hm d hd) (hR _ hd hs))

theorem small (ht : SmallCheck m R L U)
    (hm : ∀ d ∈ D, m ≤ d) (hR : ∀ d ∈ D, Smooth235 d → ByList R d)
    (hU : ∀ d ∈ D, ByList U d) : density (theta n) D id ≤ 24/143 :=
  two_layers W.pos W.pa.pos W.pb.pos W.A W.B (fun _ h => W.positive h)
    W.invs.1 W.invs.2 ht.2 (W.basic_layers ht.1 ht.2.2.1 hm hR hU)

theorem tail (ht : TailCheck R L M U)
    (hm : ∀ d ∈ D, 23 ≤ d) (hR : ∀ d ∈ D, Smooth235 d → ByList R d)
    (hU : ∀ d ∈ D, ByList U d) : density (theta n) D id ≤ 24/143 := by
  obtain ⟨hL,h1,h2,h3⟩ := ht
  rcases W.bounds.2 with he | ⟨ha,hb⟩
  swap
  · have hr : (a:ℚ)⁻¹ ≤ 1/13 := by rw [one_div];exact inv_anti₀ (by norm_num) (by exact_mod_cast ha)
    have hs : (b:ℚ)⁻¹ ≤ 1/17 := by rw [one_div];exact inv_anti₀ (by norm_num) (by exact_mod_cast hb)
    exact two_layers W.pos W.pa.pos W.pb.pos W.A W.B (fun _ h => W.positive h)
      hr hs h2 (W.basic_layers hL h2.2.1 hm hR hU)
  refine two_layers W.pos W.pa.pos W.pb.pos W.A W.B (fun _ h => W.positive h)
    W.invs.1 W.invs.2 h1 ?_
  intro d hd
  obtain ⟨i,hi,h⟩ := hU _ hd
  have hi' := h2.2.1.2 i hi
  have hcp := coprime W.pa W.lo hi'
  by_cases hb : b ∣ d
  · exact .inr (.inr (.inl ⟨i,hi,(coprime W.pb (W.lo.trans W.lt.le) hi').mul_dvd_of_dvd_of_dvd h hb⟩))
  by_cases ha : a ∣ d
  swap
  · have hs := W.smooth (W.div _ hd) ha hb
    exact .inl (W.base hd hs hL (hm d hd) (hR _ hd hs))
  by_cases ha' : a^2 ∣ d
  · exact .inr (.inr (.inr ⟨i,hi,(hcp.pow_right 2).mul_dvd_of_dvd_of_dvd h ha'⟩))
  right;left
  obtain ⟨k,hk⟩ := hcp.mul_dvd_of_dvd_of_dvd h ha
  have heq : i*k*a = d := by rw [mul_right_comm];exact hk.symm
  suffices hh : ByList M (i*k) by
    obtain ⟨j,hj,hjk⟩ := hh
    exact ⟨j,hj,heq ▸ mul_dvd_mul_right hjk a⟩
  rcases h3 i hi with ⟨j,hj,hji⟩ | ⟨hl,hh⟩
  · exact ⟨j,hj,hji.trans (dvd_mul_right _ _)⟩
  have hn : k ≠ 1 := by
    intro e
    have := hm _ hd
    rw [e,mul_one,he,mul_comm] at heq
    omega
  obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd hn
  have hkd : k ∣ d := dvd_of_mul_left_eq _ hk.symm
  have hka : ¬a ∣ k := by
    intro h
    apply ha'
    rw [hk,mul_assoc,pow_two]
    exact (mul_dvd_mul_left a h).trans (dvd_mul_left _ i)
  have hs := W.smooth (hkd.trans (W.div _ hd)) hka (fun h => hb (h.trans hkd))
  obtain ⟨j,hj,hj'⟩ := hh p (by simpa using hs p hp hpk)
  exact ⟨j,hj,hj'.trans (by rw [mul_comm p];exact mul_dvd_mul_left i hpk)⟩

end HerzogSchonheim.Exponents.Twin
