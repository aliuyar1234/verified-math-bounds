module

public import HerzogSchonheim.TwoHeads
public import HerzogSchonheim.PerfectPrice

/-! # A strict union deficit among projections of the actual partition -/

@[expose] public section
namespace HerzogSchonheim
open Finset
open scoped Pointwise Classical
universe u v
variable {G : Type u} [Group G] {ι : Type v}

def Separated (d e : ℕ) : Prop := ¬d ∣ e ∧ ¬e ∣ d

def Triple (S : Finset ι) (h : ι → ℕ) : Prop :=
  ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, Separated (h i) (h j) ∧
    Separated (h i) (h k) ∧ Separated (h j) (h k)

private theorem extract_triple (S : Finset ι) (h : ι → ℕ) (hp : ∀ i, 0 < h i)
    (hs : S.Nonempty) (hf : ∀ i ∈ S, ∀ j ∈ S, ∃ k ∈ S, ¬h i ∣ h k ∧ ¬h j ∣ h k) :
    Triple S h := by
  obtain ⟨i,hi,hl⟩ := exists_min_image S h hs
  have ht : (S.filter fun j => ¬h i ∣ h j).Nonempty := by
    obtain ⟨j,hj,hij,_⟩ := hf i hi i hi
    exact ⟨j,mem_filter.mpr ⟨hj,hij⟩⟩
  obtain ⟨j,hj,hj'⟩ := exists_min_image _ h ht
  obtain ⟨hj,hij⟩ := mem_filter.mp hj
  obtain ⟨k,hk,hik,hjk⟩ := hf i hi j hj
  have sep {a b : ℕ} (h : a ≤ b) (ha : 0 < a) (hn : ¬a ∣ b) : Separated a b :=
    ⟨hn,fun e => hn ((le_antisymm h (Nat.le_of_dvd ha e)) ▸ dvd_rfl)⟩
  exact ⟨i,hi,j,hj,k,hk,sep (hl j hj) (hp i) hij,sep (hl k hk) (hp i) hik,
    sep (hj' k (mem_filter.mpr ⟨hk,hik⟩)) (hp j) hjk⟩

def Deficit (M : ℕ) (N : Subgroup G) [Fintype ι] (H : ι → Subgroup G) (g : ι → G) : Prop :=
  ∃ y < M,
    let S := (univ.filter fun i => ¬N ≤ H i).filter fun i => (H i).relIndex N ∣ y
    let U := fun i => H i ⊔ N
    (M:ℚ) * Set.ncard {x : G | ∃ i ∈ S, x ∈ g i • (U i : Set G)} <
      (Nat.card G : ℚ) * (hits M (indices U S)).card ∧
      Triple S (fun i => (U i).index)

variable [Finite G] [Fintype ι] {H : ι → Subgroup G} {g : ι → G}

theorem IsPartition.deficit (P : IsPartition H g) (hc : 2 ≤ Fintype.card ι)
    (hi : Function.Injective fun i => (H i).index) (hn : (Nat.card G).primeFactors.card ≤ 5)
    (hcore : core H = ⊥) {p : ℕ} (hp : Largest p (Nat.card G)) :
    Deficit ((Nat.card G ^ 8)^2) (primeKernel p G) H g := by
  let N := primeKernel p G
  let n := Nat.card G ^ 8
  let M := n^2
  have he : n.primeFactors = (Nat.card G).primeFactors := Nat.primeFactors_pow _ (by decide)
  have hd : Nat.card G ∣ n := dvd_pow_self _ (by decide : 8 ≠ 0)
  have hg : 0 < n := pow_pos Nat.card_pos _
  have hpad : 30^8 ∣ n := pow_dvd_pow_of_dvd (P.contains_thirty hc hi hn) _
  have hn' := lt_of_lt_of_le (by decide : 1 < 30^8) (Nat.le_of_dvd hg hpad)
  have ht : TerminalPrice.{u,v} n N :=
    kernel_price hg hd hpad (by rwa [he]) (Nat.prime_of_mem_primeFactors hp.1)
      (large_max (P.remaining hc hi hn).1 hp) (by rw [he];exact hp.2)
  have hbad : ¬ ProjectedBound M 1 N (univ.filter fun i => ¬N ≤ H i) H g := by
    intro hb
    have hu := P.inactive_projected hn' hd ht hi hb
    rw [hcore,le_bot_iff] at hu
    exact primeKernel_index (G := G) (Nat.prime_of_mem_primeFactors hp.1)
      (by change p ∣ N.index;rw [hu,Subgroup.index_bot];exact Nat.dvd_of_mem_primeFactors hp.1)
  unfold ProjectedBound at hbad
  push Not at hbad
  obtain ⟨y,hy,hbad⟩ := hbad
  let S := (univ.filter fun i => ¬N ≤ H i).filter fun i => (H i).relIndex N ∣ y
  let U := fun i => H i ⊔ N
  have hbad := lt_of_not_ge hbad
  change (M:ℚ) * 1 * Set.ncard {x : G | ∃ i ∈ S, x ∈ g i • (U i : Set G)} <
    (Nat.card G : ℚ) * (hits M (indices U S)).card at hbad
  rw [mul_one] at hbad
  refine ⟨y,hy,hbad,extract_triple S (fun i => (U i).index)
    (fun _ => Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) ?_ ?_⟩
  · by_contra! he
    simp [he,indices,hits] at hbad
  intro i hi j hj
  by_contra! h
  exact hbad.not_ge (covered_by_two (a := g) (U := U) (pow_pos hg _)
    (by rw [show M = n^2 from rfl, sq];exact dvd_mul_of_dvd_left hd _) hi hj (fun k hk =>
      or_iff_not_imp_left.mpr (h k hk)))

end HerzogSchonheim
