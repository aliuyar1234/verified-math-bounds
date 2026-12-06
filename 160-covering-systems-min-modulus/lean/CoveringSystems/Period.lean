import Std

namespace CoveringSystems

/-- A common period of the congruence classes. -/
def period (S : List (Nat × Int)) : Nat := (S.map Prod.fst).prod

theorem modulus_dvd_period {S : List (Nat × Int)} {p : Nat × Int} (hp : p ∈ S) :
    p.1 ∣ period S := by
  induction S with
  | nil => simp at hp
  | cons q S ih =>
    rcases List.mem_cons.mp hp with rfl | hs
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih hs) (Nat.dvd_mul_left _ _)

theorem period_pos {S : List (Nat × Int)} (hm : ∀ p ∈ S, 0 < p.1) : 0 < period S := by
  induction S with
  | nil => decide
  | cons q S ih =>
    exact Nat.mul_pos (hm q (by simp)) (ih (fun p hp => hm p (by simp [hp])))

theorem cover_iff_period {S : List (Nat × Int)} (hm : ∀ p ∈ S, 0 < p.1) :
    (∀ n : Int, ∃ p ∈ S, (p.1 : Int) ∣ n - p.2) ↔
    (∀ i : Fin (period S), ∃ p ∈ S, (p.1 : Int) ∣ (i.val : Int) - p.2) := by
  constructor
  · intro cov i
    exact cov i.val
  · intro cov n
    have hpos : (0 : Int) < (period S : Int) := by exact_mod_cast period_pos hm
    have h0 := Int.emod_nonneg n (Int.ne_of_gt hpos)
    have hlt := Int.emod_lt_of_pos n hpos
    let i : Fin (period S) := ⟨(n % period S).toNat, by omega⟩
    obtain ⟨p, hp, hd⟩ := cov i
    have hi : (i.val : Int) = n % period S := Int.toNat_of_nonneg h0
    rw [hi] at hd
    have hpP : (p.1 : Int) ∣ (period S : Int) := Int.ofNat_dvd.mpr (modulus_dvd_period hp)
    have hdiff : (p.1 : Int) ∣ n - n % period S := by
      apply Int.dvd_trans hpP
      apply Int.dvd_of_emod_eq_zero
      simp [Int.sub_emod n (n % period S) (period S)]
    refine ⟨p, hp, ?_⟩
    have he : n - p.2 = (n - n % period S) + (n % period S - p.2) := by omega
    rw [he]
    exact Int.dvd_add hdiff hd

/-- The nonnegative representatives of a single class in a common period. -/
def classPoints (N : Nat) (p : Nat × Int) : List Nat :=
  (List.range (N / p.1)).map (fun i => (p.2 % (p.1 : Int)).toNat + p.1 * i)

theorem mem_classPoints {N x : Nat} {p : Nat × Int} (hp : 0 < p.1) (hN : p.1 ∣ N)
    (hx : x < N) (hd : (p.1 : Int) ∣ (x : Int) - p.2) : x ∈ classPoints N p := by
  have hrem := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
  rw [← Int.natCast_emod] at hrem
  have hres : x % p.1 = (p.2 % (p.1 : Int)).toNat := by omega
  apply List.mem_map.mpr
  refine ⟨x / p.1, List.mem_range.mpr ?_, ?_⟩
  · apply (Nat.div_lt_iff_lt_mul hp).2
    rwa [Nat.div_mul_cancel hN]
  · rw [← hres, Nat.mod_add_div]

/-- Counting covering classes on one period, including overlaps with multiplicity. -/
theorem period_le_sum_class_sizes {S : List (Nat × Int)} (hm : ∀ p ∈ S, 0 < p.1)
    (hc : ∀ n : Int, ∃ p ∈ S, (p.1 : Int) ∣ n - p.2) :
    period S ≤ (S.map (fun p => period S / p.1)).sum := by
  have hs : List.range (period S) ⊆ S.flatMap (classPoints (period S)) := by
    intro x h
    obtain ⟨p, hp, hd⟩ := hc x
    exact List.mem_flatMap.mpr ⟨p, hp, mem_classPoints (hm p hp) (modulus_dvd_period hp)
      (List.mem_range.mp h) hd⟩
  have h := List.nodup_range.length_le_of_subset hs
  simpa [List.length_flatMap, classPoints, Function.comp_def] using h

end CoveringSystems
