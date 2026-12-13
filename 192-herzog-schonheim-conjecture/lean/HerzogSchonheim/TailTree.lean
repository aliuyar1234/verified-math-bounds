module

public import HerzogSchonheim.BlockPrimes
public import HerzogSchonheim.BlockOrbit
import Mathlib.Tactic.Linarith

/-! # Finite certificates for the four-prime tail -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {d n : ℕ}

def ByList (R : List ℕ) (d : ℕ) : Prop := ∃ r ∈ R, r ∣ d
instance (R : List ℕ) (d : ℕ) : Decidable (ByList R d) := by unfold ByList;infer_instance

private theorem extended_shift (n : ℕ) {a b : ℕ} (hb : 0 < b) (h : a ∣ 16*b)
    (ht : moved false a ≤ moved false b) : Implies (theta n) b a := by
  have he (p : ℕ) (hp : p ≠ 2) : a.factorization p ≤ b.factorization p := by
    have hu := (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos h
      (Nat.mul_pos (by decide) hb)).ne' (Nat.mul_pos (by decide) hb).ne').mpr h p
    rw [Nat.factorization_mul (by decide : 16 ≠ 0) hb.ne',show (16:ℕ) = 2^4 by decide,Nat.factorization_pow] at hu
    simpa [
      Nat.prime_two.factorization,Finsupp.smul_apply,Finsupp.single_apply,Ne.symm hp] using hu
  apply implies_of_levels
  intro t hmem
  simp only [theta,List.mem_cons] at hmem
  rcases hmem with rfl | rfl | hmem
  · exact ht
  · exact he 5 (by decide)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hmem
  exact he p (mem_erase.mp (mem_of_mem_erase (mem_toList.mp hp))).1

noncomputable def branch (L miss Q : List ℕ) (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, r =>
    if r < m ∨ r ∈ miss then Q.all (fun q => branch L miss Q m k (q*r))
    else L.any (fun a => decide (a ∣ 16*r ∧ moved false a ≤ moved false r))

theorem branch_sound {L miss Q : List ℕ} {m r k : ℕ} (hr : 0 < r)
    (ht : branch L miss Q m k r = true)
    (hQ : ∀ q : ℕ, q.Prime → q ∣ d → q ∈ Q) (hm : m ≤ d) (ho : d ∉ miss)
    (hd : 0 < d) (h : r ∣ d) : ∃ a ∈ L, Implies (theta n) d a := by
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

def GoodRow (R S miss L : List ℕ) (c : ℚ) : Prop :=
  checkList L 1 = true ∧ valueList L 1 ≤ c ∧ (∀ a ∈ L, a ∣ 210^8) ∧
  (∀ a ∈ R, 0 < a ∧ branch L miss [2,3,5] 15 7 a = true) ∧
  (∀ a ∈ S, 0 < a ∧ branch L miss [2,3,5,7] 15 7 (7*a) = true)

noncomputable instance (R S miss L : List ℕ) (c : ℚ) : Decidable (GoodRow R S miss L c) := by
  unfold GoodRow
  infer_instance

namespace SevenData
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} (W : SevenData n H g)
include W

omit [Finite G] [Fintype ι] in
theorem factors {i : ι} : ∀ q : ℕ, q.Prime → q ∣ (H i).index → q ∈ [2,3,5,7] := by
  intro q hq hd
  simpa using W.primes q hq (hd.trans ((H i).index_dvd_card.trans W.div))

omit [Finite G] in
theorem row_price {R S miss L : List ℕ} {c : ℚ} (ht : GoodRow R S miss L c)
    (hm : ∀ i, 15 ≤ (H i).index) (ho : ∀ i, (H i).index ∉ miss)
    (hR : ∀ i, ¬7 ∣ (H i).index → ByList R (H i).index)
    (hS : ∀ i t, (H i).index = 7*t → ByList S t) :
    density (theta n) (indices H univ) id ≤ c := by
  obtain ⟨ht,hc,hL,hr,hs⟩ := ht
  refine (W.calc_list L ht hL ?_).trans hc
  intro d hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  have hp := hm i
  by_cases hh : 7 ∣ (H i).index
  · obtain ⟨t,he⟩ := hh
    obtain ⟨a,ha,h⟩ := hS i t he
    exact branch_sound (Nat.mul_pos (by decide) (hs a ha).1) (hs a ha).2 W.factors hp
      (ho i) (by omega) (by rw [he];exact mul_dvd_mul_left 7 h)
  obtain ⟨a,ha,h⟩ := hR i hh
  refine branch_sound (hr a ha).1 (hr a ha).2 ?_ hp (ho i) (by omega) h
  intro q hq hd
  have := W.factors q hq hd
  simp at this ⊢
  exact this.imp_right fun h => h.imp_right fun h => h.resolve_right fun he => hh (he ▸ hd)

end SevenData
end HerzogSchonheim.Exponents
