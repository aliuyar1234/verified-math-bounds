module

public import HerzogSchonheim.TenCentral

/-! # Parity of the long cycles -/

public section
namespace HerzogSchonheim.Exponents
open MulAction Subgroup Equiv Perm Finset
open scoped Classical Pointwise
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem uniform_sign (f : Perm X) {n : ℕ} (hn : n = 4 ∨ n = 8) (ho : f^n = 1)
    (hu : f.support ⊆ (f^(n/2)).support) :
    sign f = (-1 : ℤˣ) ^ (f.support.card / n) := by
  have he : f.cycleType = Multiset.replicate f.cycleType.card n := by
    refine Multiset.eq_replicate.mpr ⟨rfl,?_⟩
    intro k hk
    have hd := (dvd_of_mem_cycleType hk).trans (orderOf_dvd_of_pow_eq_one ho)
    have hl := two_le_of_mem_cycleType hk
    have ht : ¬k ∣ n/2 := by
      intro h
      rw [cycleType] at hk
      obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hk
      rw [← Finset.mem_def] at hc
      change 2 ≤ c.support.card at hl
      change c.support.card ∣ n/2 at h
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hh := (mem_cycleFactorsFinset_iff.mp hc).1
      rw [← hh.orderOf, (eq_cycleOf_of_mem_cycleFactorsFinset_iff f c hc x).mpr hx] at h
      have hxf : x ∈ f.support := cycleOf_mem_cycleFactorsFinset_iff.mp
        (((eq_cycleOf_of_mem_cycleFactorsFinset_iff f c hc x).mpr hx) ▸ hc)
      exact mem_support.mp (hu hxf) (by rw [← cycleOf_pow_apply_self,orderOf_dvd_iff_pow_eq_one.mp h];rfl)
    rcases hn with rfl|rfl
    · exact (by decide : ∀ a ∈ Icc 2 4, a ∣ 4 → ¬a ∣ 4/2 → a = 4)
        _ (mem_Icc.mpr ⟨hl,Nat.le_of_dvd (by decide) hd⟩) hd ht
    exact (by decide : ∀ a ∈ Icc 2 8, a ∣ 8 → ¬a ∣ 8/2 → a = 8)
      _ (mem_Icc.mpr ⟨hl,Nat.le_of_dvd (by decide) hd⟩) hd ht
  rw [sign_of_cycleType_eq_replicate (by omega) he,ite_eq_right (by rcases hn with rfl|rfl <;> decide),
    f.card_fixedPoints,Nat.sub_sub_self f.sum_cycleType_le,sum_cycleType]

theorem four_fix (hc : Nat.card X = 10) (f : Perm X) (ho : f^4 = 1)
    (hf : (f^2).support.card = 8) (hs : sign f = 1) : f.support.card = 8 := by
  have hu := support_pow_le f 2
  suffices hh : f.support ⊆ (f^2).support by rw [Subset.antisymm hh hu,hf]
  intro x hx
  by_contra hn
  have h1 := mem_support.mp hx
  have h2 : f (f x) = x := by simpa [sq] using notMem_support.mp hn
  let g := swap x (f x)*f
  have hg : g^2 = f^2 := by
    unfold g
    rw [sq,sq,← mul_assoc,mul_assoc _ f,mul_swap_eq_swap_mul,h2,swap_comm (f x),swap_mul_self_mul]
  have hi : g.support.card ≤ 8 := by
    have hl : ({x,f x} : Finset X) ⊆ g.supportᶜ := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|hz
      · simp [g]
      rw [hz];simp [g,h2]
    have := Finset.card_le_card hl
    rw [Finset.card_pair h1.symm,Finset.card_compl,← Nat.card_eq_fintype_card,hc] at this
    omega
  have he : g.support = (g^2).support := (Finset.eq_of_subset_of_card_le
    (support_pow_le g 2) (by rw [hg,hf];exact hi)).symm
  have hsg := uniform_sign g (.inl rfl) (by rw [show 4 = 2*2 by decide,pow_mul,hg,← pow_mul,ho]) he.le
  rw [he,hg,hf,show sign g = -1 by unfold g;rw [map_mul,sign_swap h1.symm,hs,mul_one]] at hsg
  contradiction

end HerzogSchonheim.Exponents

