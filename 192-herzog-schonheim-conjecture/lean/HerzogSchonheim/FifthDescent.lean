module

public import HerzogSchonheim.FamilyResult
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


def FullPrice {K : Type u} [Group K] [Finite K] {I : Type v} [Fintype I] (n : ℕ)
    (U : I → Subgroup K) : Prop :=
  density (theta n) (indices U univ) id +
    101/100 * density (theta n) (indices U (marked U)) id +
    11/100 * density (theta n) (indices U (enriched U)) id +
    3/50 * density (theta n) (indices U (added U)) id ≤
    3/4 * rate n * (1 + 101/100 * mass U (marked U) + 11/100 * mass U (enriched U) +
      3/50 * mass U (added U))

theorem Family.full_price {K : Type u} [Group K] [Finite K] {I : Type v} [Fintype I] {p : ℕ}
    {U : I → Subgroup K} {a : I → K} (W : Family n p U a)
    (hN : ∀ V : Subgroup K, V.index = 7 → ¬V.Normal) : FullPrice n U := by
  let E := indices U (added U)
  let M := indices U (enriched U)
  have he (d : ℕ) (h : d ∈ E) : d ∈ M ∨ 200 ∣ d := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2.imp_left (fun h => mem_image.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
  have hd (d : ℕ) (h : d ∈ E) : 0 < d := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact W.posi _
  have hh : density (theta n) E id ≤ density (theta n) M id + 1/200 := by
    have hu := W.toFifth.scheme.2 _ ((by decide : 200 ∣ 210^8).trans W.pad)
    rw [one_div,← show wt (theta n) 200 = (200:ℚ)⁻¹ by simpa using hu.2,
      ← prob_pass hu.1,density,density,← avg_add]
    apply avg_mono
    intro x
    have hc : (∃ d ∈ E, Pass (theta n) (id d) x) →
        (∃ d ∈ M, Pass (theta n) (id d) x) ∨ Pass (theta n) 200 x := by
      rintro ⟨d,hD,hx⟩
      rcases he _ hD with hm | hm
      · exact .inl ⟨d,hm,hx⟩
      exact .inr (pass_dvd (by decide) (hd _ hD) hm x hx)
    refine (flag_mono hc).trans ?_
    generalize (∃ d ∈ M, Pass (theta n) (id d) x) = H
    generalize (Pass (theta n) 200 x) = K
    by_cases h : H <;> by_cases k : K <;> simp [h,k,flag]
  have hh' := W.price hN
  unfold Local29 EnrichedPrice at hh'
  unfold FullPrice
  unfold E M at hh
  linarith only [hh,hh']

set_option maxHeartbeats 2800000 in
theorem fifth_inactive [Fintype (G ⧸ N)] (hn : 0 < n) (h10 : 10 ∣ n) (hd : Nat.card G ∣ n)
    (B : Comparison.{u,v} (theta n) (fun _ : Subgroup (G ⧸ N) => 1))
    (localPrice : ∀ {I : Type v} [Fintype I] (U : I → Subgroup N) (a : I → N), IsPartition U a →
      (∀ i, U i ≠ ⊤) → FullPrice n U)
    (P : IsPartition H g) (hi : Function.Injective fun i => (H i).index) : N ≤ core H := by
  refine le_iInf fun i => Subgroup.normal_le_normalCore.mpr ?_
  by_contra hb
  let S := univ.filter (fun j => ¬N ≤ H j)
  have hs : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  let V := fun j => (H j).subgroupOf N
  let A (x : G) := S.filter (Touch H g N x)
  let M := S.filter fun j => Mark (V j)
  let D (x : G) := M.filter (Touch H g N x)
  let E := S.filter fun j => Chosen (V j)
  let Y (x : G) := E.filter (Touch H g N x)
  let E2 := S.filter fun j => Added (V j)
  let Y2 (x : G) := E2.filter (Touch H g N x)
  let F (T : Finset J) := density (theta n) T (fun j => (H j).relIndex N)
  have heq (x : G) : D x = (A x).filter (fun j => Mark (V j)) := by
    ext k
    simp [A,D,M,and_comm,and_left_comm]
  have hey (x : G) : Y x = (A x).filter (fun j => Chosen (V j)) := by
    ext k
    simp [A,Y,E,and_comm,and_left_comm]
  have hey2 (x : G) : Y2 x = (A x).filter (fun j => Added (V j)) := by
    ext k
    simp [A,Y2,E2,and_comm,and_left_comm]
  have hu (x : G) : F (A x) + 101/100 * F (D x) + 11/100 * F (Y x) + 3/50 * F (Y2 x) ≤
      3/4 * rate n * (mass V (A x) + 101/100 * mass V (D x) + 11/100 * mass V (Y x) + 3/50 * mass V (Y2 x)) := by
    rw [heq,hey,hey2]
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
    let L := (univ : Finset T).filter fun k => Chosen (V k.val)
    have hy : indices (fun k : T => V k.val) L = indices V (T.filter fun k => Chosen (V k)) := by
      ext d
      simp [indices,L,and_assoc,and_left_comm]
    have hv' : mass (fun k : T => V k.val) L = mass V (T.filter fun k => Chosen (V k)) := by
      unfold mass L
      rw [sum_filter,sum_filter,← T.sum_attach]
      rfl
    let L2 := (univ : Finset T).filter fun k => Added (V k.val)
    have hy2 : indices (fun k : T => V k.val) L2 = indices V (T.filter fun k => Added (V k)) := by
      ext d
      simp [indices,L2,and_assoc,and_left_comm]
    have hv2 : mass (fun k : T => V k.val) L2 = mass V (T.filter fun k => Added (V k)) := by
      unfold mass L2
      rw [sum_filter,sum_filter,← T.sum_attach]
      rfl
    change density (theta n) (indices (fun k : T => V k.val) univ) id +
      101/100 * density (theta n) (indices (fun k : T => V k.val) Z) id +
      11/100 * density (theta n) (indices (fun k : T => V k.val) L) id +
      3/50 * density (theta n) (indices (fun k : T => V k.val) L2) id ≤
      3/4 * rate n * (1 + 101/100 * mass (fun k : T => V k.val) Z +
        11/100 * mass (fun k : T => V k.val) L + 3/50 * mass (fun k : T => V k.val) L2) at hc
    rw [hi',hz,hm',hy,hv',hy2,hv2] at hc
    simpa only [F,indices,density,mem_image,exists_exists_and_eq_and,id_eq,V,Subgroup.relIndex] using hc
  obtain ⟨hc,he⟩ := theta_scheme hn h10
  have hh : (Nat.card G:ℚ) * (3/4 * rate n * mass H S) < ∑ x : G, F (A x) :=
    unit_mass ⟨hc.of_dvd hd,he⟩ hs hi.injOn B g
  have hm : (Nat.card G:ℚ) * (3/4 * rate n * mass H M) ≤ ∑ x : G, F (D x) := by
    rcases M.eq_empty_or_nonempty with h0 | h0
    · simp [D,F,density,avg_const,flag,h0,mass]
    exact (unit_mass ⟨hc.of_dvd hd,he⟩ h0 hi.injOn B g).le
  have hy : (Nat.card G:ℚ) * (3/4 * rate n * mass H E) ≤ ∑ x : G, F (Y x) := by
    rcases E.eq_empty_or_nonempty with h0 | h0
    · simp [Y,F,density,avg_const,flag,h0,mass]
    exact (unit_mass ⟨hc.of_dvd hd,he⟩ h0 hi.injOn B g).le
  have hy2 : (Nat.card G:ℚ) * (3/4 * rate n * mass H E2) ≤ ∑ x : G, F (Y2 x) := by
    rcases E2.eq_empty_or_nonempty with h0 | h0
    · simp [Y2,F,density,avg_const,flag,h0,mass]
    exact (unit_mass ⟨hc.of_dvd hd,he⟩ h0 hi.injOn B g).le
  have hsum := sum_le_sum (s := univ) fun x _ => hu x
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
    sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hsum
  have h1 : (∑ x : G, mass V (A x)) = (Nat.card G:ℚ) * mass H S := general_mass N S H g
  have h2 : (∑ x : G, mass V (D x)) = (Nat.card G:ℚ) * mass H M := general_mass N M H g
  have h3 : (∑ x : G, mass V (Y x)) = (Nat.card G:ℚ) * mass H E := general_mass N E H g
  have h4 : (∑ x : G, mass V (Y2 x)) = (Nat.card G:ℚ) * mass H E2 := general_mass N E2 H g
  rw [h1,h2,h3,h4] at hsum
  linarith

end HerzogSchonheim.Exponents
