module

public import HerzogSchonheim.PackResult
public import HerzogSchonheim.OuterLayer
public import HerzogSchonheim.FactorPrice
import all HerzogSchonheim.DistantDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Splitting off the indices divisible by a large prime -/

public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n p : ℕ}

omit [Finite G] [Fintype ι] in
private theorem layer_split (hn : 0 < n) (hpad : 210^8 ∣ n) (hdiv : Nat.card G ∣ n)
    (S : Finset ι) {U : Finset ℕ} (h : ∀ i ∈ S, (H i).index ∈ U ∨ p ∣ (H i).index) (hp : p ∣ n) :
    density (theta n) (indices H S) id ≤ density (theta n) U id + (p:ℚ)⁻¹ := by
  have hs := (theta_scheme hn ((by decide : 10 ∣ 210^8).trans hpad)).1
  have hf := hs.2 _ hp
  rw [← hf.2,← prob_pass hf.1,density,density,← avg_add]
  apply avg_mono
  intro x
  have hu : (∃ i ∈ indices H S, Pass (theta n) (id i) x) →
      (∃ i ∈ U, Pass (theta n) (id i) x) ∨ Pass (theta n) p x := by
    rintro ⟨i,hi,hx⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rcases h j hj with hv | hv
    · exact .inl ⟨_,hv,hx⟩
    exact .inr (pass_dvd (Nat.pos_of_dvd_of_pos hp hn)
      (Nat.pos_of_dvd_of_pos ((H j).index_dvd_card.trans hdiv) hn) hv x hx)
  refine (flag_mono hu).trans ?_
  generalize (∃ i ∈ U, Pass (theta n) (id i) x) = H
  generalize (Pass (theta n) p x) = K
  by_cases h : H <;> by_cases k : K <;> simp [h,k,flag]

theorem distant_price (P : IsPartition H g) (ht : ∀ i, H i ≠ ⊤)
    (hG : ∀ A : Subgroup G, A ≠ ⊤ → 7 ≤ A.index)
    (hn : 0 < n) (hpad : 210^8 ∣ n) (hdiv : Nat.card G ∣ n)
    (hp : p.Prime) (hl : 89 ≤ p) (he : n.primeFactors = {2,3,5,7,p}) : DistantPrice n H := by
  have hinv := inv_anti₀ (by norm_num : (0:ℚ)<89) (show (89:ℚ) ≤ p by exact_mod_cast hl)
  have hr : 113/500 ≤ rate n := by
    have hu : rate n = 8/35 * (1-(p:ℚ)⁻¹) := by
      have h2 : 2 ≠ p := by omega
      have h3 : 3 ≠ p := by omega
      have h5 : 5 ≠ p := by omega
      have h7 : 7 ≠ p := by omega
      rw [rate,he]
      norm_num [h2,h3,h5,h7]
      ring
    linarith
  by_cases hpair : ∃ i, (H i).index = 8 ∧ HasSevenFactor (H i)
  · obtain ⟨_,hi,hj⟩ := hpair
    exact factor_price P ht hG hn hpad hdiv hr hi hj
  push Not at hpair
  let T := univ.filter (fun i => ¬p ∣ (H i).index)
  let V (i : T) := H i.val
  let Z := univ.filter (fun i => Mark (H i))
  let Y := univ.filter (fun i => Mark (V i))
  let β := mass H Z
  have hβ : 0 ≤ β := sum_nonneg fun _ _ => by positivity
  have hq (q : ℕ) (hq : q.Prime) (hd : q ∣ n) :
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = p := by
    have := hq.mem_primeFactors hd hn.ne'
    simpa [he] using this
  have hpack : Pack n V (fun i => g i.val) β := by
    refine ⟨hn,hpad,hdiv,hr,?_,?_,hG,fun h => P.disjoint (fun e => h (Subtype.ext e)),
      fun i => ht i.val,hβ,fun h => mark_mass P hG h⟩
    · intro q h hd
      simp at h
      have hu : q.Prime := by rcases h with rfl | rfl | rfl <;> decide
      have := hq _ hu hd
      omega
    intro i q hqd hd
    have hu := hq _ hqd (hd.trans ((V i).index_dvd_card.trans hdiv))
    have hne : q ≠ p := fun e => (mem_filter.mp i.property).2 (e ▸ hd)
    omega
  have hu := hpack.price (fun i => hpair i.val)
  have hpn := Nat.dvd_of_mem_primeFactors (show p ∈ n.primeFactors by rw [he];simp)
  have hh : 7*p ∣ n := ((Nat.coprime_primes (by decide : Nat.Prime 7) hp).mpr
    (by omega)).mul_dvd_of_dvd_of_dvd (dvd_trans (by decide) hpad) hpn
  by_cases hlarge : ∀ i, 89 ≤ (H i).index
  · exact distant_big hn hpad hdiv hr hlarge
  push Not at hlarge
  obtain ⟨i,hi⟩ := hlarge
  have h1 := outer_layer P ht hG hn hpad hdiv hp hl hpn hq hi univ (U := indices V univ) (by
    intro i _
    by_cases h : p ∣ (H i).index
    · exact .inr h
    exact .inl (mem_image.mpr ⟨⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩,mem_univ _,rfl⟩))
  have h2 := layer_split (H := H) hn hpad hdiv Z (U := indices V Y) (by
    intro i hi
    by_cases h : p ∣ (H i).index
    · exact .inr (((Nat.coprime_primes (by decide : Nat.Prime 7) hp).mpr
        (by omega)).mul_dvd_of_dvd_of_dvd (mem_filter.mp hi).2.dvd h)
    exact .inl (mem_image.mpr ⟨⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩,
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,rfl⟩)) hh
  rw [Nat.cast_mul,mul_inv] at h2
  change density (theta n) (indices V univ) id + 69/100 * density (theta n) (indices V Y) id ≤
    819/5000 + 69/100 * (339/2000 * β) at hu
  change density (theta n) (indices H univ) id + 69/100 * density (theta n) (indices H Z) id ≤
    3/4 * rate n * (1 + 69/100 * β)
  linarith only [hu,h1,h2,hr,hβ,hinv,mul_le_mul_of_nonneg_right hr hβ]

end HerzogSchonheim.Exponents
