module

public import HerzogSchonheim.TailPrices

/-! # The mixed-support dichotomy in the two tails -/

public section
namespace HerzogSchonheim
open Finset

theorem TailData.bound {n m : ℕ} (W : TailData n m)
    {D : Finset ℕ} (hd : ∀ d ∈ D, d ∣ n) (hm : ∀ d ∈ D, m ≤ d)
    (hc : ∀ d ∈ D, ∀ e ∈ D, ¬d.Coprime e) : cost n D ≤ rate n := by
  by_cases h2 : ∀ d ∈ D, 2 ∣ d ∨ doubleTail n d
  · exact W.by_two hd hm hc h2
  by_cases h3 : ∀ d ∈ D, 3 ∣ d ∨ doubleTail n d
  · exact W.by_three hd hm h3
  push Not at h2 h3
  obtain ⟨a,ha,ha2,hsa⟩ := h2
  obtain ⟨b,hb,hb3,hsb⟩ := h3
  have mem {p d : ℕ} (hp : p.Prime) (h : d ∈ D) (hpd : p ∣ d) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
      p ∈ tailPrimes n := mem_erase.mpr ⟨hp3,mem_erase.mpr ⟨hp2,
        hp.mem_primeFactors (hpd.trans (hd d h)) W.pos.ne'⟩⟩
  obtain ⟨q,hq,hqa,hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hc a ha b hb)
  have ht := mem hq ha hqa (fun e => ha2 (e ▸ hqa)) (fun e => hb3 (e ▸ hqb))
  apply W.cross hd hm ht
  intro d h
  by_cases hq' : q ∣ d
  · exact .inr hq'
  left
  apply (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
  · obtain ⟨p,hp,hpb,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hc b hb d h)
    by_contra hn
    have hp' := mem hp hb hpb (fun e => hn (e ▸ hpd)) (fun e => hb3 (e ▸ hpb))
    exact hsb ⟨p,hp',q,ht,fun e => hq' (e ▸ hpd),hpb,hqb⟩
  · obtain ⟨p,hp,hpa,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hc a ha d h)
    by_contra hn
    have hp' := mem hp ha hpa (fun e => ha2 (e ▸ hpa)) (fun e => hn (e ▸ hpd))
    exact hsa ⟨p,hp',q,ht,fun e => hq' (e ▸ hpd),hpa,hqa⟩

end HerzogSchonheim
