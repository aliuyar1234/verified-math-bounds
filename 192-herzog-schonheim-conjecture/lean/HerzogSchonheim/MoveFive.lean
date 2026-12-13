module

public import HerzogSchonheim.Uniform
public import HerzogSchonheim.Prices
import all HerzogSchonheim.WeightedMerge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The change at five can only reduce an arithmetic union -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset Theta
open scoped Classical
variable {ι : Type*} {n : ℕ} {S : Finset ι} {d : ι → ℕ}

noncomputable def half (n p : ℕ) : Axis :=
  { axis n p (1/2) (by norm_num) (by norm_num) with cap := moved false n + 1 }

noncomputable def expanded (n : ℕ) : Box := half n 2 :: half n 5 :: (theta n).tail

theorem expanded_lcm (n : ℕ) : PreservesLcm (expanded n) := by
  intro t ht a b ha hb
  have he (p : ℕ) : (a.lcm b).factorization p = max (a.factorization p) (b.factorization p) := by
    rw [Nat.factorization_lcm ha.ne' hb.ne',Finsupp.sup_apply]
  simp only [expanded,theta,List.tail_cons,List.mem_cons] at ht
  rcases ht with rfl | rfl | rfl | ht
  · exact he 2
  · exact he 5
  · exact he 5
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
  exact he p

theorem expanded_scheme (hn : 0 < n) (h : 10 ∣ n) : Scheme (expanded n) n := by
  refine ⟨List.cons_ne_nil _ _,?_⟩
  intro d hd
  obtain ⟨hf,hw⟩ := (theta_scheme hn h).1.2 d hd
  constructor
  · intro a ha
    have hu := hf (first n false) List.mem_cons_self
    change moved false d < moved false n + 1 at hu
    simp only [moved,Bool.false_eq_true,ite_false,add_zero] at hu
    simp only [expanded,List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · change d.factorization 2 < moved false n + 1
      simp only [moved,Bool.false_eq_true,ite_false,add_zero];omega
    · change d.factorization 5 < moved false n + 1
      simp only [moved,Bool.false_eq_true,ite_false,add_zero];omega
    exact hf _ (List.mem_cons_of_mem _ ha)
  rw [← hw]
  change (1/2:ℚ) ^ d.factorization 2 * ((1/2:ℚ) ^ d.factorization 5 * wt (theta n).tail d) =
    (1/2:ℚ) ^ moved false d * wt (theta n).tail d
  simp only [moved,Bool.false_eq_true,ite_false,add_zero,pow_add,mul_assoc]

private theorem split_first (hn : 0 < n) (hd : ∀ i ∈ S, d i ∣ n) :
    density (theta n) S d ≤ density (expanded n) S d := by
  let c := (theta n).tail
  let k := moved false n + 1
  let T (x : Point) := S.filter fun i => Pass c (d i) x
  let f (x : Point) (j : ℕ) := flag (∃ i ∈ T x, moved false (d i) ≤ j)
  let g (x : Point) (j l : ℕ) := flag (∃ i ∈ T x, (d i).factorization 2 ≤ j ∧ (d i).factorization 5 ≤ l)
  have he (x : Point) : geometric (1/2) k (f x) ≤
      geometric (1/2) k fun j => geometric (1/2) k (g x j) := by
    have ha (d : ℕ) : (half n 2).level (2^d) = d := Nat.factorization_pow_self Nat.prime_two
    have hb (d : ℕ) : (half n 2).level (2^d.factorization 2 * 2^d.factorization 5) =
        moved false d := by
      rw [← pow_add,ha]
      simp [moved]
    have hs := split_axis (half n 2) (S := T x)
      (h := fun i => 2^(d i).factorization 2) (l := fun i => 2^(d i).factorization 5)
      (fun i hi => by
        refine ⟨by positivity,by positivity,?_⟩
        rw [hb]
        exact (fit_moved hn (hd i (mem_filter.mp hi).1)).1 _ List.mem_cons_self)
    simp_rw [hb,ha] at hs
    exact hs
  have h1 : density (theta n) S d = avg c (fun x => geometric (1/2) k (f x)) := by
    rw [avg_geo]
    change density (first n false :: c) S d = _
    simp only [density,avg,Pass,f,T,mem_filter,first,k,and_comm,and_left_comm]
  have h2 : density (expanded n) S d =
      avg c fun x => geometric (1/2) k fun j => geometric (1/2) k (g x j) := by
    rw [avg_geo c (1/2) k (fun x j => geometric (1/2) k (g x j))]
    have hh (j : ℕ) : (avg c fun x => geometric (1/2) k (g x j)) =
        geometric (1/2) k (fun l => avg c fun x => g x j l) :=
      avg_geo c (1/2) k (fun x l => g x j l)
    simp_rw [hh]
    change density (half n 2 :: half n 5 :: c) S d = _
    simp only [density,avg,Pass,g,T,mem_filter,and_assoc,and_comm,and_left_comm]
    rfl
  rw [h1,h2]
  exact avg_mono he

theorem theta_le_cost (hn : 0 < n) (h : 10 ∣ n) (hd : ∀ i ∈ S, d i ∣ n) :
    density (theta n) S d ≤ HerzogSchonheim.cost n (S.image d) :=
  (split_first hn hd).trans_eq (uniform (expanded_scheme hn h) (expanded_lcm n) hn hd)

end HerzogSchonheim.Exponents
