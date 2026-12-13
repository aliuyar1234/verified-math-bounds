module

public import HerzogSchonheim.InnerResidual
public import HerzogSchonheim.WeightedFinish
public import HerzogSchonheim.FourPrimes
import all HerzogSchonheim.FiberBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Active fibers in the last residual and the estimate for their weighted mass -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset Subgroup
open scoped Classical Pointwise
universe u v
variable {G : Type u} [Group G] [Finite G] {K J H : Subgroup G} {n p : ℕ}

theorem prime_le_residual [H.Normal] (hp : Nat.Prime p) (hH : ¬p ∣ H.index) :
    primeKernel p G ≤ H := by
  let : Fact p.Prime := ⟨hp⟩
  apply iSup_le
  intro P
  obtain ⟨a,he⟩ := P.isPGroup'.exists_card_eq
  have hc : Nat.Coprime (Nat.card P) H.index := by
    rw [he]
    exact (hp.coprime_iff_not_dvd.mpr hH).pow_left a
  rw [← relIndex_eq_one]
  exact Nat.eq_one_of_dvd_coprimes hc (relIndex_dvd_card _ _) (relIndex_dvd_index_of_normal _ _)

theorem Pad.chain (h : Pad G n p) :
    ∃ K J H : Subgroup G, MaxBoth.{u,v} n p K ∧ MaxPsi.{u,v} n p K J ∧
      MaxRated.{u,v} n p J H ∧ primeKernel p G ≤ H ∧ H ≤ J ∧ J ≤ K := by
  obtain ⟨K,J,hk,hj⟩ := h.two.{u,v}
  obtain ⟨H,hh⟩ := hj.last
  have : H.Normal := hh.1.2.choose
  exact ⟨K,J,H,hk,hj,hh,prime_le_residual h.prime hh.1.2.choose_spec.1,hh.1.1,hj.1⟩

variable {ι : Type v} [Fintype ι] {U : ι → Subgroup G} {g : ι → G}

noncomputable def active (H : Subgroup G) (U : ι → Subgroup G) := univ.filter (fun i => ¬H ≤ U i)

theorem active_nonempty [H.Normal] (hp : p ∈ (Nat.card G).primeFactors)
    (hn : (Nat.card G).primeFactors.card ≤ 5) (hH : ¬p ∣ H.index)
    (hc : 2 ≤ Fintype.card ι) (P : IsPartition U g)
    (hi : Function.Injective fun i => (U i).index) : (active H U).Nonempty := by
  by_contra he
  have hh (i : ι) : H ≤ U i := by
    by_contra h
    exact he ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨pq,hq⟩ := P.descend H hh
  have hsub : (Nat.card (G ⧸ H)).primeFactors ⊆ (Nat.card G).primeFactors.erase p := by
    intro q hq
    have hq1 : q ∣ H.index := Nat.dvd_of_mem_primeFactors hq
    exact mem_erase.mpr ⟨fun e => hH (e ▸ hq1),Nat.primeFactors_mono H.index_dvd_card Nat.card_pos.ne' hq⟩
  have h4 := (card_le_card hsub).trans (show ((Nat.card G).primeFactors.erase p).card ≤ 4 by
    rw [card_erase_of_mem hp];omega)
  exact repeated_iff.mp (four_primes h4 hc _ _ pq) (fun i j e => hi ((hq i).symm.trans (e.trans (hq j))))

def LastPrice (H : Subgroup G) (n : ℕ) : Prop :=
  ∀ {I : Type v} [Fintype I] (V : I → Subgroup H) (a : I → H), IsPartition V a →
    (∀ i, V i ≠ ⊤) → density (psi n) (indices V univ) id ≤ 121/200 * rate n

variable [H.Normal]

omit [H.Normal] in
private theorem on_slice (hl : LastPrice.{u,v} H n) (P : IsPartition U g) (x : G) :
    density (psi n) ((active H U).filter (Touch U g H x)) (fun i => (U i).relIndex H) ≤
      121/200 * rate n * mass (fun i => (U i).subgroupOf H) ((active H U).filter (Touch U g H x)) := by
  let V := fun i => (U i).subgroupOf H
  let A := (active H U).filter (Touch U g H x)
  rcases A.eq_empty_or_nonempty with h0 | ⟨j,hj⟩
  · simp [show (active H U).filter (Touch U g H x) = ∅ from h0,density,avg_const,flag,mass]
  obtain ⟨hj,hx⟩ := mem_filter.mp hj
  have hu := (mem_filter.mp hj).2
  have hp : PartitionOn univ U g := by simpa [PartitionOn, IsPartition] using P
  obtain ⟨r,hr⟩ := hp.restrict H x
  let T := univ.filter (Touch U g H x)
  have ht (k : ι) (hk : k ∈ T) : V k ≠ ⊤ := by
    intro he
    have hj' : j ∈ T := mem_filter.mpr ⟨mem_univ _,hx⟩
    change PartitionOn T V r at hr
    have heq : j = k := (hr (r j)).unique ⟨hj',mem_own V r j⟩
      ⟨hk,by rw [he,mem_leftCoset_iff];trivial⟩
    subst k
    exact hu (relIndex_eq_one.mp (show (V j).index = 1 by rw [he,index_top]))
  have he : (active H U).filter (Touch U g H x) = T := by
    ext k
    simp only [active,T,mem_filter,mem_univ,true_and]
    refine and_iff_right_of_imp ?_
    intro h hk
    exact ht k (mem_filter.mpr ⟨mem_univ _,h⟩) (index_eq_one.mp (relIndex_eq_one.mpr hk))
  have hr' : IsPartition (fun k : T => V k.val) (fun k => r k.val) := hr.onSubtype
  have hm : mass V T = 1 := by
    unfold mass
    rw [← T.sum_attach]
    exact hr'.mass
  rw [he,hm,mul_one]
  have hc := hl _ _ hr' (fun k => ht k.val k.property)
  have hi' : indices (fun k : T => V k.val) univ = indices V T := by
    ext d
    simp [indices]
  rw [hi'] at hc
  simpa only [indices,density,mem_image,exists_exists_and_eq_and,id_eq,V,relIndex] using hc

set_option maxHeartbeats 480000 in
omit [Finite G] in
theorem last_mass [Fintype G] [Fintype (G ⧸ H)] (h : Pad G n p)
    (hl : LastPrice.{u,v} H n) (P : IsPartition U g)
    (hi : Function.Injective fun i => (U i).index)
    (j : Subgroup (G ⧸ H) → ℕ)
    (hc : Comparison.{u,v} (psi n) (fun D => (2/3:ℚ) ^ j D)) :
    (∑ i ∈ active H U, (2/3:ℚ) ^ j ((U i ⊔ H).map (QuotientGroup.mk' H)) / (U i).index)
      ≤ 121/125 * mass U (active H U) := by
  let S := active H U
  let w (i : ι) := (2/3:ℚ) ^ j ((U i ⊔ H).map (QuotientGroup.mk' H))
  have hh := Comparison.upper (N := H) (c := psi n) (w := fun D => (2/3:ℚ) ^ j D) hc S U g
  have h1 := discounted_mass (G := G) (H := U) (S := S) (N := H) (g := g) (w := w) (h.ps.of_dvd h.hd) hi.injOn (fun i _ => by unfold w;positivity) hh
  have h2 := sum_le_sum (s := univ) (fun x _ => on_slice hl P x)
  rw [← mul_sum,general_mass] at h2
  have he := (psi_scheme h.pos ((by decide : 70 ∣ 5040).trans h.full)).2
  rw [he] at h1
  have hr : 0 < (Nat.card G:ℚ) * rate n := by
    have hpos : 0 < rate n := by
      have ht : (0:ℚ) < n.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr h.pos)
      rw [totient_rate] at ht
      exact pos_of_mul_pos_right ht (Nat.cast_nonneg _)
    exact mul_pos (Nat.cast_pos.mpr Nat.card_pos) hpos
  apply le_of_mul_le_mul_left _ hr
  change _ * (∑ i ∈ S, w i / (U i).index) ≤ _
  unfold S at *
  linarith only [h1,h2]

end HerzogSchonheim.Exponents

