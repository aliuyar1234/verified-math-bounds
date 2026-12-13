module

public import HerzogSchonheim.EightActive
public import HerzogSchonheim.ThetaDescent
import Mathlib.Tactic.Linarith
public import HerzogSchonheim.WeightedSolvable
public import HerzogSchonheim.WeightedFinish
public import HerzogSchonheim.FiberBound
import all HerzogSchonheim.FiberBound

/-! # Reweighting marked fibers in the presence of a fifth prime -/

public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {N : Subgroup G} [N.Normal]
variable {J : Type v} [Fintype J] {H : J → Subgroup G} {g : J → G} {n : ℕ}

def DistantPrice {K : Type u} [Group K] {I : Type v} [Fintype I] (n : ℕ) (U : I → Subgroup K) : Prop :=
  let Z := univ.filter fun i => Mark (U i)
  density (theta n) (indices U univ) id + 69/100 * density (theta n) (indices U Z) id ≤
    3/4 * rate n * (1 + 69/100 * mass U Z)

theorem distant_inactive [Fintype (G ⧸ N)] (hn : 0 < n) (h10 : 10 ∣ n) (hd : Nat.card G ∣ n)
    (B : Comparison.{u,v} (theta n) (fun _ : Subgroup (G ⧸ N) => 1))
    (localPrice : ∀ {I : Type v} [Fintype I] (U : I → Subgroup N) (a : I → N), IsPartition U a →
      (∀ i, U i ≠ ⊤) → DistantPrice n U)
    (P : IsPartition H g) (hi : Function.Injective fun i => (H i).index) : N ≤ core H := by
  refine le_iInf fun i => Subgroup.normal_le_normalCore.mpr ?_
  by_contra hb
  let S := univ.filter (fun j => ¬N ≤ H j)
  have hs : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  let V := fun j => (H j).subgroupOf N
  let A (x : G) := S.filter (Touch H g N x)
  let M := S.filter fun j => Mark (V j)
  let D (x : G) := M.filter (Touch H g N x)
  let F (T : Finset J) := density (theta n) T (fun j => (H j).relIndex N)
  have heq (x : G) : D x = (A x).filter (fun j => Mark (V j)) := by
    ext k
    simp [A,D,M,and_comm,and_left_comm]
  have hu (x : G) : F (A x) + 69/100 * F (D x) ≤
      3/4 * rate n * (mass V (A x) + 69/100 * mass V (D x)) := by
    rw [heq]
    rcases (A x).eq_empty_or_nonempty with h0 | ⟨j,hj⟩
    · simp [F,density,avg_const,flag,h0,mass]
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
    rw [he,hm]
    have hc := localPrice _ _ hr' (fun k => ht k.val k.property)
    have hi' : indices (fun k : T => V k.val) univ = indices V T := by
      ext d
      simp [indices]
    let Z := (univ : Finset T).filter fun k => Mark (V k.val)
    have hz : indices (fun k : T => V k.val) Z = indices V (T.filter fun k => Mark (V k)) := by
      ext d
      simp [indices,Z,and_assoc,and_left_comm]
    have hm' : mass (fun k : T => V k.val) Z = mass V (T.filter fun k => Mark (V k)) := by
      unfold mass Z
      rw [sum_filter,sum_filter,← T.sum_attach]
      rfl
    change density (theta n) (indices (fun k : T => V k.val) univ) id +
      69/100 * density (theta n) (indices (fun k : T => V k.val) Z) id ≤
      3/4 * rate n * (1 + 69/100 * mass (fun k : T => V k.val) Z) at hc
    rw [hi',hz,hm'] at hc
    simpa only [F,indices,density,mem_image,exists_exists_and_eq_and,id_eq,V,Subgroup.relIndex] using hc
  obtain ⟨hc,he⟩ := theta_scheme hn h10
  have hh : (Nat.card G:ℚ) * (3/4 * rate n * mass H S) < ∑ x : G, F (A x) :=
    unit_mass ⟨hc.of_dvd hd,he⟩ hs hi.injOn B g
  have hm : (Nat.card G:ℚ) * (3/4 * rate n * mass H M) ≤ ∑ x : G, F (D x) := by
    rcases M.eq_empty_or_nonempty with h0 | h0
    · simp [D,F,density,avg_const,flag,h0,mass]
    exact (unit_mass ⟨hc.of_dvd hd,he⟩ h0 hi.injOn B g).le
  have hsum := sum_le_sum (s := univ) fun x _ => hu x
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,← mul_sum] at hsum
  have h1 : (∑ x : G, mass V (A x)) = (Nat.card G:ℚ) * mass H S := general_mass N S H g
  have h2 : (∑ x : G, mass V (D x)) = (Nat.card G:ℚ) * mass H M := general_mass N M H g
  rw [h1,h2] at hsum
  linarith

end HerzogSchonheim.Exponents
