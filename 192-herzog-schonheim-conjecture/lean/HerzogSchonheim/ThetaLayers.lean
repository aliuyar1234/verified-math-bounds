module

public import HerzogSchonheim.SmoothCover
public import HerzogSchonheim.DensityShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two layers have a combined price at most 2/11 -/

public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {n p : ℕ} {D : Finset ℕ} {c : Box}

private theorem layer_join {L M : Finset ℕ}
    (hL : ∀ a ∈ L, 0 < a ∧ ∃ b ∈ M, 0 < b ∧ b ∣ a)
    (hp : 0 < p) (hD : ∀ d ∈ D, (∃ a ∈ L, Implies c d a) ∨ ∃ b ∈ M, Implies c d (b*p)) :
    density c D id + density c L (fun a => a*p) ≤
      density c L id + density c M (fun b => b*p) := by
  unfold density
  rw [← avg_add,← avg_add]
  refine avg_mono fun x => ?_
  simp only [id_eq]
  have hu : (∃ d ∈ D, Pass c d x) → (∃ a ∈ L, Pass c a x) ∨ ∃ b ∈ M, Pass c (b*p) x := by
    rintro ⟨d,hd,hx⟩
    rcases hD _ hd with ⟨a,ha,hh⟩ | ⟨b,hb,hh⟩
    · exact .inl ⟨a,ha,hh x hx⟩
    exact .inr ⟨b,hb,hh x hx⟩
  have hv : (∃ a ∈ L, Pass c (a*p) x) → (∃ a ∈ L, Pass c a x) ∧ ∃ b ∈ M, Pass c (b*p) x := by
    rintro ⟨a,ha,hx⟩
    obtain ⟨ha',b,hb,hb',h⟩ := hL _ ha
    exact ⟨⟨a,ha,pass_dvd ha' (Nat.mul_pos ha' hp) (dvd_mul_right _ _) x hx⟩,
      b,hb,pass_dvd (Nat.mul_pos hb' hp) (Nat.mul_pos ha' hp) (mul_dvd_mul_right h _) x hx⟩
  refine (add_le_add (flag_mono hu) (flag_mono hv)).trans ?_
  generalize (∃ i ∈ L, Pass c i x) = H
  generalize (∃ i ∈ M, Pass c (i*p) x) = K
  by_cases hh : H <;> by_cases hk : K <;> simp [flag,hh,hk]

private theorem combine {d l h r : ℚ} (hr : 0 ≤ r) (hr' : r ≤ 1/11)
    (hl : l ≤ 61/360) (hh : h ≤ 11/36) (hd : d + r*l ≤ l + r*h) : d ≤ 2/11 := by
  have hl' := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1-r by linarith)
  have hh' := mul_le_mul_of_nonneg_left hh hr
  linarith

theorem layer_price (hn : 0 < n) (h30 : 30^8 ∣ n) (hp : p.Prime) (hp11 : 11 ≤ p)
    (hpn : p ∣ n) (hd : ∀ d ∈ D, d ∣ n) (hm : ∀ d ∈ D, 12 ≤ d)
    (hpair : ∀ d ∈ D, ∀ e ∈ D, ¬d.Coprime e)
    (hs : ∀ d ∈ D, ¬p ∣ d → Smooth235 d)
    (hdiv : ∀ d ∈ D, ∃ k, 8 ≤ k ∧ k ∣ d ∧ Smooth235 k) :
    density (theta n) D id ≤ 2/11 := by
  obtain ⟨R,hR,hl,hr⟩ := choose_row hpair
  let L := R.2.toFinset
  let M := highList.toFinset
  let c := theta n
  have hc := (theta_scheme hn ((by decide : 10 ∣ 30^8).trans h30)).1
  obtain ⟨hcheck,hprice,hlist⟩ := low_calc _ hl
  have hL (a : ℕ) (h : a ∈ L) := hlist _ (List.mem_toFinset.mp h)
  have hM : ∀ a ∈ M, a ∣ 30^8 := by decide
  have hpos {a : ℕ} (h : a ∣ 30^8) := Nat.pos_of_dvd_of_pos h (by decide)
  have hcp : p.Coprime (30^8) := (hp.coprime_iff_not_dvd.mpr (by
    intro h
    have hh := hp.dvd_factorial.mp (h.trans (by decide : 30 ∣ Nat.factorial 5))
    omega)).pow_right _
  have hshift (T : Finset ℕ) (ht : ∀ a ∈ T, a ∣ 30^8) :
      density c T (fun a => a*p) = (p:ℚ)⁻¹ * density c T id := by
    have hp' := hc.2 _ hpn
    have hf (a : ℕ) (h : a ∈ T) : a*p ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (hcp.symm.coprime_dvd_left (ht _ h)) ((ht _ h).trans h30) hpn
    exact (density_shift c T id hp.pos (fun i hi => ⟨hpos (ht _ hi),(hc.2 _ (hf i hi)).1⟩)
      hp'.1).trans (by rw [show wt c p = _ from hp'.2])
  have hv : density c D id + density c L (fun a => a*p) ≤
      density c L id + density c M (fun b => b*p) := by
    refine layer_join ?_ hp.pos ?_
    · intro a ha
      obtain ⟨h,b,hb,hba⟩ := hL _ ha
      have hb' : b ∈ M := List.mem_toFinset.mpr hb
      exact ⟨hpos h,b,hb',hpos (hM b hb'),hba⟩
    intro d h
    by_cases hpd : p ∣ d
    · obtain ⟨k,hk,hkd,hsk⟩ := hdiv _ h
      obtain ⟨a,ha,hak⟩ := hsk.high hk
      have ha' : a ∈ M := List.mem_toFinset.mpr ha
      have ha'' := hM a ha'
      exact .inr ⟨a,ha',fun x => pass_dvd (Nat.mul_pos (hpos ha'') hp.pos)
        (Nat.pos_of_dvd_of_pos (hd _ h) hn)
        ((hcp.symm.coprime_dvd_left ha'').mul_dvd_of_dvd_of_dvd (hak.trans hkd) hpd) x⟩
    obtain ⟨a,ha,hu⟩ := (hs _ h hpd).low hR (hm _ h) (hr _ h (hs _ h hpd)) n
    exact .inl ⟨a,List.mem_toFinset.mpr ha,hu⟩
  rw [hshift L (fun a ha => (hL _ ha).1),hshift M hM] at hv
  have he : density c L id ≤ 61/360 := (theta_table hc _ (fun a h => (hlist a h).1.trans h30) hcheck).trans_le hprice
  have hf : density c M id ≤ 11/36 := (theta_table hc _ (fun a h => (hM a (List.mem_toFinset.mpr h)).trans h30) high_calc.1).trans_le high_calc.2
  exact combine (inv_nonneg.mpr (Nat.cast_nonneg _))
    (by rw [one_div];exact inv_anti₀ (by norm_num) (by exact_mod_cast hp11)) he hf hv

end HerzogSchonheim.Exponents
