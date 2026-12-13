module

public import HerzogSchonheim.Bands
public import HerzogSchonheim.NoSevenFactor
import Mathlib.Tactic.Linarith

/-! # Factoring large smooth projection indices -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical Pointwise
variable {d n : ℕ}

def factorsTree (L miss Q : List ℕ) (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, r =>
    if r < m ∨ r ∈ miss then Q.all (fun q => factorsTree L miss Q m k (q*r))
    else decide (ByList L r)

theorem factorsTree_sound {L miss Q : List ℕ} {m r k : ℕ} (hr : 0 < r)
    (ht : factorsTree L miss Q m k r = true)
    (hQ : ∀ q : ℕ, q.Prime → q ∣ d → q ∈ Q) (hm : m ≤ d) (ho : d ∉ miss)
    (hd : 0 < d) (h : r ∣ d) : ByList L d := by
  induction k generalizing r with
  | zero => simp [factorsTree] at ht
  | succ k ih =>
    rw [factorsTree] at ht
    split at ht
    next ht' =>
      obtain ⟨u,hu⟩ := h
      have hn : u ≠ 1 := by intro e;rw [e,mul_one] at hu;subst d;exact (ht'.resolve_right ho).not_ge hm
      obtain ⟨q,hq,hqu⟩ := Nat.exists_prime_and_dvd hn
      have hh : q*r ∣ d := by rw [hu,mul_comm q];exact mul_dvd_mul_left _ hqu
      exact ih (Nat.mul_pos hq.pos hr) (List.all_eq_true.mp ht q
        (hQ q hq ((dvd_mul_right _ _).trans hh))) hh
    obtain ⟨a,ha,hh⟩ := of_decide_eq_true ht
    exact ⟨a,ha,hh.trans h⟩

namespace Family
open Subgroup
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n p : ℕ} (W : Family n p H g)
include W

omit [Fintype ι] in
theorem inactive_image (ha : ∃ i, (H i).index < 29 ∧ ¬7 ∣ (H i).normalCore.index) (j : ι) :
    ByList [10,15,16,24,25,27,36] (H j).index := by
  obtain ⟨i,hpi,hi⟩ := ha
  let V := H j ⊔ (H i).normalCore
  have hn : V ≠ ⊤ := by
    by_cases hij : i = j
    · subst j
      change H i ⊔ (H i).normalCore ≠ ⊤
      rw [sup_of_le_left (H i).normalCore_le]
      exact W.proper i
    intro ht
    exact Set.disjoint_left.mp (project_disjoint (W.part.disjoint hij)) (mem_own H g i)
      (by change g i ∈ g j • (V : Set G);rw [ht,mem_leftCoset_iff];trivial)
  have no7 : ¬7 ∣ V.normalCore.index :=
    fun h => hi (h.trans (index_dvd_of_le (normal_le_normalCore.mpr le_sup_right)))
  have hv : V.index ∣ (H j).index := index_dvd_of_le le_sup_left
  have hs : Smooth235 V.index := by
    intro q hq hqd
    have hp : ¬p ∣ V.index := fun h => W.small_core hpi (h.trans (index_dvd_of_le le_sup_right))
    have hh := W.toFifth.smooth (hv.trans (W.order j)) hp q hq hqd
    have he : q ≠ 7 := fun e => no7 ((e ▸ hqd : 7 ∣ V.index).trans (index_dvd_of_le V.normalCore_le))
    simpa [he] using hh
  have he : V.index ∉ [8,9,12,18] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (h | h | h | h)
    · exact no7 (eight_active W.min h)
    · exact no7 (nine_active W.min h)
    · exact W.no_twelve h
    exact no7 (W.active_eighteen h)
  have hh : ByList [10,15,16,24,25,27,36] V.index :=
    factorsTree_sound (k := 6) (Q := [2,3,5]) (by decide : 0 < 1) (by decide +kernel)
      (fun q hq h => by simpa using hs q hq h) (W.min _ hn) he
      (Nat.pos_of_ne_zero index_ne_zero_of_finite) (one_dvd _)
  obtain ⟨a,ha,hh⟩ := hh
  exact ⟨a,ha,hh.trans hv⟩

omit [Fintype ι] in
theorem divisor_28 {i j : ι} {t : ℕ} (hi : (H i).index = 28) (hij : i ≠ j)
    (hdiv : (H j ⊔ (H i).normalCore).index ∣ t) (h2 : 2 ∣ t) :
    ByList [8,14,20,30,36,50,54] t := by
  by_cases h : 7 ∣ t
  · exact ⟨14,by simp,by omega⟩
  let V := H j ⊔ (H i).normalCore
  obtain ⟨hl,h12,hp,hd⟩ := W.project (W.small_core (i := i) (by omega)) hij
  have hi7 : 7 ∣ (H i).normalCore.index :=
    (show 7 ∣ (H i).index by rw [hi];decide).trans (index_dvd_of_le (H i).normalCore_le)
  have hdis := (project_disjoint (W.part.disjoint hij)).symm
  have hv7 : 7 ∣ V.normalCore.index := active_both W.min hi7 (by omega) hdis.symm
  have hmiss : V.index ∉ [9,10,12,18] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (he | he | he | he)
    · have := nine_partner he hv7 hdis
      omega
    · have := ten_partner he hv7 hdis
      omega
    · contradiction
    obtain ⟨C,hC,hc⟩ := W.pair_blocks (.inl he) hv7
    have := eighteen_blocks W.min he hC (by omega) hdis
    omega
  have hf : ∀ q : ℕ, q.Prime → q ∣ V.index → q ∈ [2,3,5] := by
    intro q hq hqd
    have hh := W.toFifth.smooth (hd.trans (W.order j)) hp q hq hqd
    have he : q ≠ 7 := fun e => h ((e ▸ hqd : 7 ∣ V.index).trans hdiv)
    simpa [he] using hh
  have hc : ByList [8,15,16,20,24,25,27,36] V.index :=
    factorsTree_sound (k := 6) (by decide : 0 < 1) (by decide +kernel) hf hl hmiss
      (Nat.pos_of_ne_zero index_ne_zero_of_finite) (one_dvd _)
  obtain ⟨a,ha,hh⟩ := hc
  have hu := hh.trans hdiv
  simp [ByList,or_and_right,exists_or]
  simp at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

omit [Fintype ι] in
theorem mark_28 (hN : ∀ V : Subgroup G, V.index = 7 → ¬V.Normal)
    {i : ι} (hi : (H i).index = 28) (hn : ¬Mark (H i))
    {j : ι} (hj : Mark (H j)) {t : ℕ} (ht : (H j).index = 7*t) :
    ByList [8,14,20,30,36,50,54] t ∨ 7 ∣ t := by
  have hdiv : (H j ⊔ (H i).normalCore).index ∣ t := by
    refine (hj.factor_or_divides ht).resolve_left ?_
    rintro ⟨U,hu,h7,h5⟩
    have hv : ¬7 ∣ (H i ⊔ U.normalCore).index :=
      fun h => hn (Mark.of_image W.min h7 h5 h)
    have htop : H i ⊔ U.normalCore = ⊤ := by
      by_contra hb
      have hh := index_dvd_of_le (le_sup_left : H i ≤ H i ⊔ U.normalCore)
      rw [hi] at hh
      exact (by decide : ∀ d ∈ Icc 7 28, d ∣ 28 → ¬7 ∣ d → False) _
        (mem_Icc.mpr ⟨W.min _ hb,Nat.le_of_dvd (by decide) hh⟩) hh hv
    exact no_seven_factor W.min hN (by rw [hi];decide) (by omega) h7 hu htop
  by_cases h : 7 ∣ t
  · exact .inr h
  left
  have hij : i ≠ j := by intro e;subst j;contradiction
  have h2 : 2 ∣ t := by
    by_contra h2
    have hn' := W.part.marked_pair W.min hj hn ht
    rw [hi] at hn'
    exact hn' ((((Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left 2).mul_left
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h)).symm)
  exact W.divisor_28 hi hij hdiv h2

end Family
end HerzogSchonheim.Exponents
