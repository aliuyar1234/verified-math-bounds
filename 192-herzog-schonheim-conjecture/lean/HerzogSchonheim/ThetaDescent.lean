module

public import HerzogSchonheim.MoveFive
public import HerzogSchonheim.WeightedSolvable
public import HerzogSchonheim.WeightedFinish
public import HerzogSchonheim.FiberBound
import all HerzogSchonheim.FiberBound

/-! # Descent with the change at five -/

public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {N : Subgroup G} [N.Normal]
variable {J : Type v} [Fintype J] {H : J → Subgroup G} {g : J → G} {n : ℕ}

theorem theta_inactive_direct [Fintype (G ⧸ N)] (hn : 0 < n) (h10 : 10 ∣ n) (hd : Nat.card G ∣ n)
    (B : Comparison.{u,v} (theta n) (fun _ : Subgroup (G ⧸ N) => 1))
    (localPrice : ∀ {I : Type v} [Fintype I] (U : I → Subgroup N) (a : I → N), IsPartition U a →
      (∀ i, U i ≠ ⊤) → density (theta n) (indices U univ) id ≤ 3/4 * rate n)
    (P : IsPartition H g) (hi : Function.Injective fun i => (H i).index) : N ≤ core H := by
  refine le_iInf fun i => Subgroup.normal_le_normalCore.mpr ?_
  by_contra hb
  let S := univ.filter (fun j => ¬N ≤ H j)
  have hs : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  let V := fun j => (H j).subgroupOf N
  let A (x : G) := S.filter (Touch H g N x)
  have hu (x : G) : density (theta n) (A x) (fun j => (H j).relIndex N) ≤
      3/4 * rate n * mass V (A x) := by
    rcases (A x).eq_empty_or_nonempty with h0 | ⟨j,hj⟩
    · simp [density,avg_const,flag,h0,mass]
    obtain ⟨hj,hx⟩ := mem_filter.mp hj
    have hu := (mem_filter.mp hj).2
    have hp : PartitionOn univ H g := by simpa [PartitionOn, IsPartition] using P
    obtain ⟨r,hr⟩ := hp.restrict N x
    let T := univ.filter (Touch H g N x)
    have ht (k : J) (hk : k ∈ T) : V k ≠ ⊤ := by
      intro he
      have hj' : j ∈ T := mem_filter.mpr ⟨mem_univ _,hx⟩
      change PartitionOn T V r at hr
      have heq : j = k := (hr (r j)).unique ⟨hj',mem_own V r j⟩
        ⟨hk,by rw [he,mem_leftCoset_iff];trivial⟩
      subst k
      exact hu (Subgroup.relIndex_eq_one.mp (show (V j).index = 1 by rw [he,Subgroup.index_top]))
    have he : A x = T := by
      ext k
      simp only [A,S,T,mem_filter,mem_univ,true_and]
      refine and_iff_right_of_imp ?_
      intro h hk
      exact ht k (mem_filter.mpr ⟨mem_univ _,h⟩)
        (Subgroup.index_eq_one.mp (Subgroup.relIndex_eq_one.mpr hk))
    have hr' : IsPartition (fun k : T => V k.val) (fun k => r k.val) := hr.onSubtype
    have hm : mass V T = 1 := by
      unfold mass
      rw [← T.sum_attach]
      exact hr'.mass
    rw [he,hm,mul_one]
    have hc := localPrice _ _ hr' (fun k => ht k.val k.property)
    have hi' : indices (fun k : T => V k.val) univ = indices V T := by
      ext d
      simp [indices]
    rw [hi'] at hc
    simpa only [indices,density,mem_image,exists_exists_and_eq_and,id_eq,V,Subgroup.relIndex] using hc
  obtain ⟨hc,he⟩ := theta_scheme hn h10
  have hh := unit_mass ⟨hc.of_dvd hd,he⟩ hs hi.injOn B g
  have hsum := sum_le_sum (s := univ) fun x _ => hu x
  rw [← mul_sum] at hsum
  unfold V A at hsum
  rw [general_mass,mul_left_comm] at hsum
  exact hh.not_ge hsum

theorem theta_inactive [Fintype (G ⧸ N)] (hn : 0 < n) (h10 : 10 ∣ n) (hd : Nat.card G ∣ n)
    (B : Comparison.{u,v} (theta n) (fun _ : Subgroup (G ⧸ N) => 1))
    (localPrice : ∀ {I : Type v} [Fintype I] (U : I → Subgroup N) (a : I → N), IsPartition U a →
      (∀ i, U i ≠ ⊤) → cost n (indices U univ) ≤ 3/4 * rate n)
    (P : IsPartition H g) (hi : Function.Injective fun i => (H i).index) : N ≤ core H := by
  refine theta_inactive_direct hn h10 hd B ?_ P hi
  intro I _ U a h ha
  have hh (d : ℕ) (h : d ∈ indices U univ) : id d ∣ n := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (U j).index_dvd_card.trans (N.card_subgroup_dvd_card.trans hd)
  have he := theta_le_cost hn h10 hh
  rw [image_id] at he
  exact he.trans (localPrice U a h ha)

end HerzogSchonheim.Exponents
