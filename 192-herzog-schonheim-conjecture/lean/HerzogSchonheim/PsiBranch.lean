module

public import HerzogSchonheim.InnerEasy
import Mathlib.Tactic.Linarith

/-! # Finite certificates with both five and seven moved -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Psi
open Finset
open scoped Classical
variable {d n : ℕ}

private theorem extended_shift (n : ℕ) {a b : ℕ} (hb : 0 < b) (h : a ∣ 16*b)
    (ht : moved true a ≤ moved true b) : Implies (psi n) b a := by
  have he (p : ℕ) (hp : p ≠ 2) : a.factorization p ≤ b.factorization p := by
    have hu := (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos h
      (Nat.mul_pos (by decide) hb)).ne' (Nat.mul_pos (by decide) hb).ne').mpr h p
    rw [Nat.factorization_mul (by decide : 16 ≠ 0) hb.ne',show (16:ℕ) = 2^4 by decide,Nat.factorization_pow] at hu
    simpa [
      Nat.prime_two.factorization,Finsupp.smul_apply,Finsupp.single_apply,Ne.symm hp] using hu
  apply implies_of_levels
  intro t hmem
  simp only [psi,List.mem_cons] at hmem
  rcases hmem with rfl | rfl | rfl | hmem
  · exact ht
  · exact he 5 (by decide)
  · exact he 7 (by decide)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hmem
  exact he p (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase (mem_toList.mp hp)))).1

noncomputable def branch (L miss Q : List ℕ) (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, r =>
    if r < m ∨ r ∈ miss then Q.all (fun q => branch L miss Q m k (q*r))
    else L.any (fun a => decide (a ∣ 16*r ∧ moved true a ≤ moved true r))

theorem branch_sound {L miss Q : List ℕ} {m r k : ℕ} (hr : 0 < r)
    (ht : branch L miss Q m k r = true)
    (hQ : ∀ q : ℕ, q.Prime → q ∣ d → q ∈ Q) (hm : m ≤ d) (ho : d ∉ miss)
    (hd : 0 < d) (h : r ∣ d) : ∃ a ∈ L, Implies (psi n) d a := by
  induction k generalizing r with
  | zero => simp [branch] at ht
  | succ k ih =>
    rw [branch] at ht
    split at ht
    next ht' =>
      obtain ⟨u,hu⟩ := h
      have hn : u ≠ 1 := by intro e;rw [e,mul_one] at hu;subst d;exact (ht'.resolve_right ho).not_ge hm
      obtain ⟨q,hq,hqu⟩ := Nat.exists_prime_and_dvd hn
      have hh : q*r ∣ d := by rw [hu,mul_comm q];exact mul_dvd_mul_left _ hqu
      exact ih (Nat.mul_pos hq.pos hr) (List.all_eq_true.mp ht q
        (hQ q hq ((dvd_mul_right _ _).trans hh))) hh
    obtain ⟨a,ha,hh⟩ := List.any_eq_true.mp ht
    obtain ⟨h1,h2⟩ := of_decide_eq_true hh
    exact ⟨a,ha,fun x hx => extended_shift n hr h1 h2 x (pass_dvd hr hd h x hx)⟩


def Checked (p m : ℕ) (R miss L : List ℕ) : Prop :=
  (∀ a ∈ L, a ∣ 210^8*p) ∧ checkList L 1 = true ∧
  valueList L 1 ≤ 121/200 * (16/77) ∧
  ∀ r ∈ R, 0 < r ∧ branch L miss [p,2,3,5,7] m 9 r = true

noncomputable instance (p m : ℕ) (R miss L : List ℕ) : Decidable (Checked p m R miss L) := by
  unfold Checked;infer_instance

theorem padded {p : ℕ} (h : Last n p) : 210^8 * p ∣ n := by
  have hc : p.Coprime 210 := h.prime.coprime_iff_not_dvd.mpr
    ((by decide : ∀ q ∈ [11,13,17,19,23], ¬q ∣ 210) p h.mem)
  exact (hc.pow_right 8).symm.mul_dvd_of_dvd_of_dvd h.pad h.pd

theorem price {p m : ℕ} {R miss L : List ℕ} {D : Finset ℕ}
    (h : Last n p) (ht : Checked p m R miss L)
    (hd : ∀ d ∈ D, d ∣ n ∧ m ≤ d ∧ d ∉ miss ∧ ByList R d) :
    density (psi n) D id ≤ 121/200 * rate n := by
  refine le_trans (b := density (psi n) L.toFinset id) ?_ ?_
  · apply avg_mono
    intro x
    refine flag_mono ?_
    rintro ⟨d,hD,hx⟩
    obtain ⟨hd,hm,ho,r,hr,hrd⟩ := hd d hD
    have hh := ht.2.2.2 r hr
    obtain ⟨a,ha,he⟩ := branch_sound (n := n) hh.1 hh.2 (h.smooth hd) hm ho
      (Nat.pos_of_dvd_of_pos hd h.pos) hrd
    exact ⟨a,List.mem_toFinset.mpr ha,he x hx⟩
  rw [psi_table h.ps _ (fun a ha => (ht.1 a ha).trans (padded h)) ht.2.1]
  exact ht.2.2.1.trans (mul_le_mul_of_nonneg_left h.low_rate (by norm_num))

set_option maxHeartbeats 15000000

theorem at16 : ∀ p ∈ [11,13,17,19,23], Checked p 16 [8,20,30] [] [16,24,20,30,8*p] := by
  decide +kernel

theorem blocks16 : ∀ p ∈ [11,13,17,19,23], Checked p 16 [8,14] [] [16,24,28,42,8*p,14*p] := by
  decide +kernel

theorem at18 : ∀ p ∈ [11,13,17,19,23], Checked p 18 [9,84,16] [] [18,27,32,48,9*p,84,16*p] := by
  decide +kernel

theorem at20 : ∀ p ∈ [11,13,17,19,23], Checked p 20 [10,45,42,16] [] [32,20,48,30,42,45,16*p,10*p] := by
  decide +kernel

end HerzogSchonheim.Exponents.Psi
