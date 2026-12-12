import FugledeCyclic.Squarefree
import FugledeCyclic.Saturation

namespace FugledeCyclic
open Finset
variable {N p n m s e t : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem split_squarefree {k : ℕ} (hm : Squarefree m) (hk : k ≠ 0) :
    ∃ e t, m = (Nat.gcd k m * e) * t ∧ e ∣ 2 ∧ ¬2 ∣ t ∧ (e*t).Coprime k := by
  let s := Nat.gcd k m
  let u := m/s
  have he : s*u = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hu : u.Coprime k := by
    simpa [u,s,Nat.gcd_comm] using Nat.coprime_div_gcd_of_squarefree hm hk
  have hsu : Squarefree (s*u) := he.symm ▸ hm
  have hsf := ((Nat.squarefree_mul (Nat.coprime_of_squarefree_mul hsu)).mp hsu).2
  let e := Nat.gcd u 2
  let t := u/e
  have het : e*t = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have ht : t.Coprime 2 := Nat.coprime_div_gcd_of_squarefree hsf (by decide : 2 ≠ 0)
  refine ⟨e,t,?_,Nat.gcd_dvd_right .., Nat.prime_two.coprime_iff_not_dvd.mp ht.symm, ?_⟩
  · rw [mul_assoc,het]; exact he.symm
  · rwa [het]

theorem reduced_size (hp : p.Prime) (he : N = p^n*(s*e))
    (hm : p.Coprime (s*e)) (hs : s ∣ A.card) (he2 : e ∣ 2) (hc : e.Coprime A.card)
    (h : IsSpectralPair N A B) :
    A.card = p^(pureZeroLevels N p n B).card*s := by
  let r := p^(pureZeroLevels N p n B).card*s
  have hd : r ∣ A.card := by
    refine ((Nat.coprime_mul_iff_right.mp hm).1.pow_left _).mul_dvd_of_dvd_of_dvd ?_ hs
    rw [h.2.1]
    exact pureZeroLevels_dvd hp ⟨s*e,he⟩ B
  have hle : A.card ≤ r*e := by simpa [r,mul_assoc] using h.fiberBound hp he hm
  have hk := card_pos.mpr h.1
  obtain ⟨d,hd⟩ := hd
  rw [hd] at hk hle hc
  have hdle := Nat.le_of_mul_le_mul_left hle (Nat.pos_of_mul_pos_right hk)
  have hpos := Nat.pos_of_mul_pos_left hk
  have h2 := Nat.le_of_dvd (by decide : 0 < 2) he2
  have hd1 : d = 1 := by
    by_contra hn
    have heq : e = 2 := by omega
    have hdq : d = 2 := by omega
    rw [heq,hdq] at hc
    exact Nat.prime_two.coprime_iff_not_dvd.mp hc (dvd_mul_left ..)
  exact hd.trans (by rw [hd1,mul_one])

theorem project_unused (_hp : p.Prime) (he : N = p^n*m)
    (hm : Squarefree m) (hcop : p.Coprime m) (hs : m = (s*e)*t) (ho : ¬2 ∣ t)
    (hc : (e*t).Coprime A.card) (h : IsSpectralPair N A B) [NeZero (p^n*(s*e))] :
    Projects (p^n*(s*e)) A B := by
  rw [hs] at hm hcop
  have hat := Nat.coprime_of_squarefree_mul hm
  have ht := ((Nat.squarefree_mul hat).mp hm).2
  have ht' := (Nat.coprime_mul_iff_right.mp hcop).2
  exact project_squarefree (by rw [he,hs,← mul_assoc]) ht ((ht'.pow_left n).mul_left hat)
    ho (Nat.coprime_mul_iff_left.mp hc).2 h

theorem IsSpectralPair.size_formula (h : IsSpectralPair N A B)
    (hp : p.Prime) (he : N = p^n*m) (hm : Squarefree m) (hcop : p.Coprime m) :
    A.card = p^(pureZeroLevels N p n B).card*Nat.gcd A.card m := by
  obtain ⟨e,t,hs,he2,ho,hc⟩ := split_squarefree hm (card_pos.mpr h.1).ne'
  let s := Nat.gcd A.card m
  let M := p^n*(s*e)
  have hne : N = M*t := by unfold M; rw [he]; conv_lhs => rhs; rw [hs]
                           rw [← mul_assoc]
  have : NeZero M := ⟨left_ne_zero_of_mul (hne ▸ NeZero.ne N : M*t ≠ 0)⟩
  have hh : Projects M A B := project_unused hp he hm hcop hs ho hc h
  have hps : p.Coprime (s*e) := (Nat.coprime_mul_iff_right.mp (hs ▸ hcop : p.Coprime ((s*e)*t))).1
  have ha := card_image_of_injOn hh.1
  have hr := reduced_size hp (N := M) (n := n) rfl hps
    (by rw [ha]; exact Nat.gcd_dvd_left ..) he2
    (by rw [ha]; exact (Nat.coprime_mul_iff_left.mp hc).1) hh.2.2
  rw [ha,red_levels (hne.trans (mul_comm ..)) (dvd_mul_right ..) hh.2.1] at hr
  exact hr

theorem theoremA_size_dvd (hp : p.Prime) (_hn : 1 ≤ n) (hm : Squarefree m)
    (hcop : p.Coprime m) [NeZero (p^n*m)] (A : Finset (ZMod (p^n*m)))
    (h : IsSpectral (p^n*m) A) : A.card ∣ p^n*m := by
  obtain ⟨B,h⟩ := h
  have hn : (pureZeroLevels _ p n B).card ≤ n := by
    simpa [Nat.card_Icc] using card_le_card (pureZeroLevels_subset p n B)
  rw [h.size_formula hp rfl hm hcop]
  exact Nat.mul_dvd_mul (pow_dvd_pow _ hn) (Nat.gcd_dvd_right ..)

end FugledeCyclic
