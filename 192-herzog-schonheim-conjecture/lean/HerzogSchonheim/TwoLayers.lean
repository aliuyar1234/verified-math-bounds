module

public import HerzogSchonheim.FourPrimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Two additional primes above a fixed support -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {n a b : ℕ} {D : Finset ℕ} {L M U Z : List ℕ}

def Layer (L : List ℕ) := checkList L 1 = true ∧ ∀ x ∈ L, x ∣ 30^8
noncomputable instance (L : List ℕ) : Decidable (Layer L) := by unfold Layer;infer_instance

def Layered (n a b : ℕ) (D : Finset ℕ) (L M U Z : List ℕ) :=
  ∀ d ∈ D, (∃ i ∈ L, Implies (theta n) d i) ∨ (∃ i ∈ M, i*a ∣ d) ∨
    (∃ i ∈ U, i*b ∣ d) ∨ (∃ i ∈ Z, i*a^2 ∣ d)

private theorem flags {d l m u z r s : Prop}
    (h : d → l ∨ m ∨ u ∨ z) (h1 : r → l ∧ m) (h2 : s → l ∧ u) :
    flag d + flag r + flag s ≤ flag l + flag m + flag u + flag z := by
  by_cases hl : l
  · have hh : flag d ≤ 1 := by by_cases hd : d <;> simp [hd,flag]
    have hz : 0 ≤ flag z := by by_cases hz : z <;> simp [hz,flag]
    have hm := flag_mono (show r → m from fun h => (h1 h).2)
    have hu := flag_mono (show s → u from fun h => (h2 h).2)
    rw [show flag l = 1 by simp [flag,hl]]
    linarith
  have hr : ¬r := fun h => hl (h1 h).1
  have hs : ¬s := fun h => hl (h2 h).1
  have hu := flag_mono (show d → m ∨ u ∨ z from fun hd => (h hd).resolve_left hl)
  refine le_trans (add_le_add_left (add_le_add_left hu _) _) ?_
  by_cases hm : m <;> by_cases hu : u <;> by_cases hz : z <;>
    norm_num [flag,hl,hr,hs,hm,hu,hz]

private theorem layer_shift (hn : 0 < n) (hpad : 30^8*a ∣ n) (ha : 0 < a) (hl : Layer L) :
    density (theta n) L.toFinset (fun i => i*a) = (a:ℚ)⁻¹ * valueList L 1 := by
  have h30 := (dvd_mul_right _ _).trans hpad
  have hc := (theta_scheme hn ((by decide : 10 ∣ 30^8).trans h30)).1
  have hf := hc.2 _ ((dvd_mul_left _ _).trans hpad)
  have he (i : ℕ) (hi : i ∈ L.toFinset) := hl.2 i (List.mem_toFinset.mp hi)
  have hh := density_shift (theta n) L.toFinset id ha (fun i hi =>
    ⟨Nat.pos_of_dvd_of_pos (he i hi) (by decide),
      (hc.2 _ ((mul_dvd_mul_right (he i hi) _).trans hpad)).1⟩) hf.1
  rw [hf.2,theta_table hc L (fun i hi => (hl.2 _ hi).trans h30) hl.1] at hh
  exact hh

def Layers (L M U Z : List ℕ) (r s : ℚ) : Prop :=
  Layer L ∧ Layer M ∧ Layer U ∧ Layer Z ∧
  (∀ i ∈ L, ByList M i ∧ ByList U i) ∧
  valueList L 1 ≤ valueList M 1 ∧ valueList L 1 ≤ valueList U 1 ∧ 0 ≤ valueList Z 1 ∧
  valueList L 1 + r*(valueList M 1 - valueList L 1) + s*(valueList U 1 - valueList L 1) +
    r^2 * valueList Z 1 ≤ 24/143

noncomputable instance (L M U Z : List ℕ) (r s : ℚ) : Decidable (Layers L M U Z r s) := by
  unfold Layers
  infer_instance

theorem two_layers (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hpad : 30^8*a^2 ∣ n) (hpad' : 30^8*b ∣ n)
    (hd : ∀ d ∈ D, 0 < d) {r s : ℚ} (hr : (a:ℚ)⁻¹ ≤ r) (hs : (b:ℚ)⁻¹ ≤ s)
    (ht : Layers L M U Z r s) (h : Layered n a b D L M U Z) :
    density (theta n) D id ≤ 24/143 := by
  obtain ⟨hl,hm,hu,hz,hcov,h1,h2,h3,h4⟩ := ht
  have hp := (mul_dvd_mul_left (30^8) (dvd_pow_self a (by decide : 2 ≠ 0))).trans hpad
  have h30 := (dvd_mul_right _ _).trans hp
  let c := theta n
  have hh : density c D id + density c L.toFinset (fun i => i*a) +
      density c L.toFinset (fun i => i*b) ≤ density c L.toFinset id +
      density c M.toFinset (fun i => i*a) + density c U.toFinset (fun i => i*b) +
      density c Z.toFinset (fun i => i*a^2) := by
    unfold density
    simp only [← avg_add]
    apply avg_mono
    intro x
    simp only [List.mem_toFinset,id_eq]
    have hpos {F : List ℕ} (hf : Layer F) {i : ℕ} (hi : i ∈ F) :=
      Nat.pos_of_dvd_of_pos (hf.2 _ hi) (by decide)
    apply flags
    · rintro ⟨d,hD,hx⟩
      rcases h d hD with ⟨i,hi,he⟩ | ⟨i,hi,he⟩ | ⟨i,hi,he⟩ | ⟨i,hi,he⟩
      · exact .inl ⟨i,hi,he _ hx⟩
      · exact .inr (.inl ⟨i,hi,pass_dvd (Nat.mul_pos (hpos hm hi) ha) (hd d hD) he x hx⟩)
      · exact .inr (.inr (.inl ⟨i,hi,pass_dvd (Nat.mul_pos (hpos hu hi) hb) (hd d hD) he x hx⟩))
      exact .inr (.inr (.inr ⟨i,hi,pass_dvd (Nat.mul_pos (hpos hz hi) (pow_pos ha _)) (hd d hD) he x hx⟩))
    · rintro ⟨i,hi,hx⟩
      obtain ⟨j,hj,he⟩ := (hcov i hi).1
      have hia := Nat.mul_pos (hpos hl hi) ha
      exact ⟨⟨i,hi,pass_dvd (hpos hl hi) hia (dvd_mul_right _ _) x hx⟩,
        j,hj,pass_dvd (Nat.mul_pos (hpos hm hj) ha) hia (mul_dvd_mul_right he _) x hx⟩
    rintro ⟨i,hi,hx⟩
    obtain ⟨j,hj,he⟩ := (hcov i hi).2
    have hib := Nat.mul_pos (hpos hl hi) hb
    exact ⟨⟨i,hi,pass_dvd (hpos hl hi) hib (dvd_mul_right _ _) x hx⟩,
      j,hj,pass_dvd (Nat.mul_pos (hpos hu hj) hb) hib (mul_dvd_mul_right he _) x hx⟩
  have hc := (theta_scheme hn ((by decide : 10 ∣ 30^8).trans h30)).1
  unfold c at hh
  rw [layer_shift hn hp ha hl,layer_shift hn hpad' hb hl,layer_shift hn hp ha hm,
    layer_shift hn hpad' hb hu,layer_shift hn hpad (pow_pos ha _) hz,
    theta_table hc L (fun i hi => (hl.2 _ hi).trans h30) hl.1,Nat.cast_pow,← inv_pow] at hh
  have hr' := pow_le_pow_left₀ (by positivity : 0 ≤ (a:ℚ)⁻¹) hr 2
  linarith only [hh,h4,mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h2),mul_le_mul_of_nonneg_right hr' h3]

end HerzogSchonheim.Exponents
