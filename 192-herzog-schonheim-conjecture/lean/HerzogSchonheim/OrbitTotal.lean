module

public import HerzogSchonheim.Propagate
public import HerzogSchonheim.LastMass
import all HerzogSchonheim.RankThree

/-! # An additive test on all transitive degrees where a given prime acts -/

@[expose] public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical
universe u v
variable {G : Type u} [Group G] [Finite G] {X : Type v} [Finite X] [MulAction G X]

structure DegreeTest (S : ℕ → Prop) (n p : ℕ) : Prop where
  zero : S 0
  add : ∀ a b, S a → S b → S (a+b)
  prime : S p
  step : ∀ a, p ≤ a → a ∣ n → S (a-1) → S a

namespace DegreeTest
variable {S : ℕ → Prop} {n p : ℕ} (T : DegreeTest S n p)
include T

theorem multiple {a b : ℕ} (ha : S a) (h : a ∣ b) : S b := by
  obtain ⟨k,rfl⟩ := h
  induction k with
  | zero => rw [mul_zero];exact T.zero
  | succ k ih => rw [Nat.mul_succ];exact T.add _ _ ih ha

omit [Finite G] in
theorem total (s : Set X) (hs : ∀ x ∈ s, orbit G x ⊆ s)
    (ht : ∀ x ∈ s, S (orbit G x).ncard) : S s.ncard := by
  suffices ∀ m : ℕ, ∀ t : Set X, t.ncard = m → (∀ x ∈ t, orbit G x ⊆ t) →
      (∀ x ∈ t, S (orbit G x).ncard) → S m from this _ s rfl hs ht
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro t he hi hh
    rcases t.eq_empty_or_nonempty with h0 | ⟨x,hx⟩
    · rw [h0,Set.ncard_empty] at he
      exact he ▸ T.zero
    let r := t \ orbit G x
    have hu : r.ncard + (orbit G x).ncard = m := by
      rw [← he]
      exact Set.ncard_sdiff_add_ncard_of_subset (hi _ hx)
    have hp : 0 < (orbit G x).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self _⟩
    have hr : S r.ncard := by
      refine ih _ (by omega) r rfl ?_ (fun y hy => hh _ hy.1)
      intro y hy z hz
      exact ⟨hi _ hy.1 hz,fun hz' => hy.2 (mem_orbit_trans (mem_orbit_symm.mp hz) hz')⟩
    exact hu ▸ T.add _ _ hr (hh _ hx)

theorem applies (hp : p.Prime) (hd : Nat.card G ∣ n)
    (A : Subgroup G) (ha : p ∣ A.normalCore.index) : S A.index := by
  suffices ∀ m : ℕ, ∀ {V : Type u} [Group V] [Finite V], Nat.card V ∣ n →
      ∀ B : Subgroup V, B.index = m → p ∣ B.normalCore.index → S m from this _ hd A rfl ha
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ _ hV B he hb
    subst m
    by_cases h : p ∣ B.index
    · exact T.multiple T.prime h
    have hmin := hp.dvd_factorial.mp (hb.trans B.index_normalCore_dvd_factorial_index)
    have hn : B ≠ ⊤ := by intro e;rw [e,index_top] at hmin;exact hp.one_lt.not_ge hmin
    by_cases hc : IsCoatom B
    · let Y := V ⧸ B
      let x : Y := QuotientGroup.mk (1:V)
      have hx : stabilizer V x = B := stabilizer_quotient _
      have hY : Nat.card Y = B.index := rfl
      have : Nontrivial Y := Finite.one_lt_card_iff_nontrivial.mp (hp.one_lt.trans_le hmin)
      have : IsPreprimitive V Y := (isCoatom_stabilizer_iff_preprimitive V x).mp (by rwa [hx])
      have htot : S ({x}ᶜ : Set Y).ncard := by
        apply T.total (G := stabilizer V x)
        · intro y hy z hz
          show z ≠ x
          rintro rfl
          exact outside (Ne.symm (show y ≠ x from hy)) hz
        intro y hy
        have hxy : x ≠ y := Ne.symm hy
        have hsub := subdegree_prime hp hxy (by rwa [hx]) (by rwa [hx])
        have hl := Set.ncard_lt_card (show orbit (stabilizer V x) y ≠ Set.univ from
          fun e => outside hxy (by rw [e];trivial))
        rw [← index_stabilizer,hY] at hl
        rw [← index_stabilizer]
        exact ih _ hl ((stabilizer V x).card_subgroup_dvd_card.trans hV) _ rfl hsub
      rw [Set.ncard_compl,Set.ncard_singleton,hY] at htot
      exact T.step _ hmin (B.index_dvd_card.trans hV) htot
    unfold IsCoatom at hc
    push Not at hc
    obtain ⟨C,hBC,hC⟩ := hc hn
    by_cases hact : p ∣ C.normalCore.index
    · exact T.multiple (ih _ (index_strictAnti hBC) hV C rfl hact) (index_dvd_of_le hBC.le)
    let F := primeKernel p V
    have hFC : F ≤ C := (Exponents.prime_le_residual hp hact).trans C.normalCore_le
    have hf : B.subgroupOf F ≠ ⊤ := by
      intro ht
      have hu : F ≤ B := relIndex_eq_one.mp (index_eq_one.mpr ht)
      exact primeKernel_index (G := V) hp (hb.trans (index_dvd_of_le (normal_le_normalCore.mpr hu)))
    have hh := normal_index_split B F
    have hlt : B.relIndex F < B.index := by
      have hl := mt index_eq_one.mp (show B ⊔ F ≠ ⊤ from
        fun e => hC (top_unique (e.ge.trans (sup_le hBC.le hFC))))
      have hv : 0 < (B ⊔ F).index := Nat.pos_of_ne_zero index_ne_zero_of_finite
      have hu : 0 < B.relIndex F := Nat.pos_of_ne_zero index_ne_zero_of_finite
      exact (lt_mul_of_one_lt_right hu (by omega : 1 < (B ⊔ F).index)).trans_eq hh
    exact T.multiple (ih _ hlt (F.card_subgroup_dvd_card.trans hV) (B.subgroupOf F) rfl
      (primeKernel_action hp _ hf)) (dvd_of_mul_right_eq _ hh)

end DegreeTest
end HerzogSchonheim

