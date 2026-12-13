module

public import HerzogSchonheim.PrimeKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Restriction to one projected coset

Choose the smallest global index among the parts active on a normal
subgroup. Its entire projected coset is active. Restriction to that
coset gives a numerical condition on distinct divisors of the order.
-/

public section
namespace HerzogSchonheim
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G}

theorem slice_gcd (U A : Subgroup G) :
    ((U.relIndex A : ℚ))⁻¹ ≤ (U.index.gcd A.index : ℚ) / U.index := by
  have hd : U.index ∣ U.relIndex A * A.index := by
    rw [← Subgroup.index_inf]
    exact Subgroup.index_dvd_of_le inf_le_left
  have hi : 0 < U.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have he : 0 < U.relIndex A := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hg := Nat.gcd_pos_of_pos_left A.index hi
  have hu := Nat.le_of_dvd (Nat.mul_pos he hg) (Nat.dvd_mul_gcd_iff_dvd_mul.mpr hd)
  field_simp
  exact_mod_cast hu

omit [Finite G] [Fintype ι] in
theorem IsPartition.active_slice (P : IsPartition H g) {N : Subgroup G} [N.Normal]
    {i j : ι} (hi : ¬N ≤ H i) (hj : Touch H g (H i ⊔ N) (g i) j) : ¬N ≤ H j := by
  intro h
  obtain ⟨x,hx⟩ := hj
  obtain ⟨a,ha,b,hb,he⟩ := Subgroup.mem_sup_of_normal_right.mp x.property
  have hb' : (g i * x.val) * b⁻¹ ∈ g j • (H j : Set G) := by
    rw [mem_leftCoset_iff,← mul_assoc]
    exact (H j).mul_mem ((mem_leftCoset_iff _).mp hx) ((H j).inv_mem (h hb))
  rw [← he, ← mul_assoc, mul_inv_cancel_right] at hb'
  have eq := (P (g i * a)).unique (y₁ := i) (y₂ := j) ⟨a,ha,rfl⟩ hb'
  exact hi (eq.symm ▸ h)

theorem IsPartition.slice_witness (P : IsPartition H g)
    (hi : Function.Injective fun i => (H i).index)
    {N : Subgroup G} [N.Normal] {p : ℕ}
    (hmin : ∀ A : Subgroup N, A ≠ ⊤ → p ≤ A.index)
    (h : ∃ i, ¬N ≤ H i) :
    ∃ (m : ℕ) (D : Finset ℕ), m ∣ N.index ∧ m ∣ Nat.card G ∧
      (∀ d ∈ D, d ∣ Nat.card G ∧ p*m ≤ d) ∧
        1 ≤ ∑ d ∈ D, (d.gcd m : ℚ) / d := by
  classical
  let T := univ.filter (fun i => ¬N ≤ H i)
  have ht : T.Nonempty := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi',he⟩ := exists_min_image T (fun i => (H i).index) ht
  let A := H i ⊔ N
  have hu := (mem_filter.mp hi').2
  have hpi : p*A.index ≤ (H i).index := by
    rw [← normal_index_split (H i) N]
    exact Nat.mul_le_mul_right _ (hmin ((H i).subgroupOf N) (fun hh => hu
      (Subgroup.relIndex_eq_one.mp (show (H i).relIndex N = 1 by
        rw [Subgroup.relIndex,hh,Subgroup.index_top]))))
  let J := {j // Touch H g A (g i) j}
  let d : J → ℕ := fun j => (H j.val).index
  refine ⟨A.index, univ.image d, Subgroup.index_dvd_of_le le_sup_right,A.index_dvd_card,?_,?_⟩
  · intro b hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact ⟨(H j.val).index_dvd_card, hpi.trans (he j.val (mem_filter.mpr
      ⟨mem_univ _,P.active_slice hu j.property⟩))⟩
  · have hin : Function.Injective d := fun j k eq => Subtype.ext (hi eq)
    rw [sum_image hin.injOn,← P.fiber_mass A (g i)]
    exact sum_le_sum fun j _ => slice_gcd (H j.val) A

theorem IsPartition.prime_witness (P : IsPartition H g)
    (hi : Function.Injective fun i => (H i).index) (hc : core H = ⊥)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G) :
    ∃ (m : ℕ) (D : Finset ℕ), ¬p ∣ m ∧ m ∣ Nat.card G ∧
      (∀ d ∈ D, d ∣ Nat.card G ∧ p*m ≤ d) ∧
        1 ≤ ∑ d ∈ D, (d.gcd m : ℚ) / d := by
  have he : ∃ i, ¬primeKernel p G ≤ H i := by
    by_contra! h
    have hu : primeKernel p G ≤ core H :=
      le_iInf fun i => Subgroup.normal_le_normalCore.mpr (h i)
    rw [hc,le_bot_iff] at hu
    exact primeKernel_index (G := G) hp (by rw [hu,Subgroup.index_bot]; exact hd)
  obtain ⟨m,D,hm,hu,hd',hw⟩ := P.slice_witness hi (primeKernel_min hp) he
  exact ⟨m,D,fun h => primeKernel_index hp (h.trans hm),hu,hd',hw⟩

end HerzogSchonheim
