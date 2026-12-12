module

public import Track175.ParityTrace

@[expose] public section

/-! Recover the spectral trace of each multiplier, subtracting its parity
continuation once and retaining the derivative row. -/
noncomputable section
namespace Track175.ScalarBook
open Occupation Elimination Words Gram Bessel Record
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem lower_sum (f : Form) (hs : Sym f) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (i+1), (if i = j then 1 else 2:ℝ) * f i j) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh : (∑ i ∈ Finset.range n, (if n = i then 1 else 2:ℝ) * f n i) =
        ∑ i ∈ Finset.range n, 2 * f i n := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ite_eq_right (Finset.mem_range.mp hi).ne',hs]
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,hh,ite_eq_left rfl,one_mul,
      Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range (n+1), f i j)]
    have he : (∑ j ∈ Finset.range n, f n j) = ∑ j ∈ Finset.range n, f j n :=
      Finset.sum_congr rfl fun _ _ => hs _ _
    simp only [Finset.sum_range_succ,Finset.sum_add_distrib,he,← Finset.mul_sum]
    ring

theorem addUp_list {α : Type} (f : α → ℝ) (s : List α) : addUp f s = (s.map f).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [addUp,List.map_cons,List.sum_cons,ih]

theorem addUp_flat {α : Type} (f : Term → ℝ) (v : α → List Term) (s : List α) :
    addUp f (s.flatMap v) = (s.map (fun x => addUp f (v x))).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [List.flatMap_cons,add_append,List.map_cons,List.sum_cons,ih]

theorem one_term (p : ℝ) (A : Set Torus) (a : Atom) (c : ℤ) :
    addUp (momentOf p A) (signedTerm a c) = momentOf p A (a,c) := by
  unfold signedTerm
  split
  · rename_i h; simp [h,addUp,momentOf]
  · simp [addUp]

theorem factor_term (p : ℝ) (A : Set Torus) (l : ℕ) (a : Atom) (c : ℤ)
    (f g : ℝ → ℝ) (h : ∀ t, a.eval t = f t * g t) :
    momentOf p A (a,factor l*c) = -(c:ℝ)*Moment A p l f g := by
  simp only [momentOf,h,Int.cast_mul,factor,Int.cast_neg,Int.cast_add,Int.cast_ofNat,
    Int.cast_natCast,Moment,momentKernel]
  have he (n : Mode) : weight A n * ((2*l+1:ℝ) * f (radius p n) * g (radius p n)) =
      (2*l+1:ℝ) * (weight A n * (f (radius p n) * g (radius p n))) := by ring
  simp_rw [he,tsum_mul_left]
  ring

def pairPrice (p : ℝ) (A : Set Torus) (l i j : ℕ) :=
  (rowAt (parityMatrix l) i j:ℝ) * full p A l i j -
    (rowAt (degreeMatrix l) i j:ℝ) * full p A l i j

theorem pair_price (p : ℝ) (A : Set Torus) (l i j : ℕ) :
    momentOf p A (.pair l (radiusAt i) (radiusAt j),pairCoeff l i j) =
      (if i = j then 1 else 2:ℝ) * pairPrice p A l i j := by
  have he (t : ℝ) : (Atom.pair l (radiusAt i) (radiusAt j)).eval t =
      radialJ l (R i) t * radialJ l (R j) t := by
    simp only [Atom.eval,radialJ,R,div_mul_eq_mul_div]
  rw [pairCoeff,mul_assoc,factor_term p A l _ _ _ _ he]
  change _ * full p A l i j = _
  unfold pairPrice
  push_cast
  split <;> ring

theorem pair_sym (p : ℝ) (A : Set Torus) (l : ℕ) : Sym (pairPrice p A l) := by
  intro i j
  have he : full p A l i j = full p A l j i := by
    apply tsum_congr
    intro n
    unfold kernel
    ring
  rw [pairPrice,pairPrice,he,rowAt_symm _ i j,rowAt_symm _ i j]

theorem row_price (p : ℝ) (A : Set Torus) (l i : ℕ) :
    addUp (momentOf p A) (rowAtoms l i) =
      (∑ j ∈ Finset.range (i+1), (if i = j then 1 else 2:ℝ) * pairPrice p A l i j) -
      2*(rowAt (degreeMatrix l) i 19:ℝ)*Moment A p l (radialJ l (R i)) (slope l) := by
  have he (t : ℝ) : (Atom.mixed l (radiusAt i)).eval t = radialJ l (R i) t * slope l t := by
    simp only [Atom.eval,radialJ,R,div_mul_eq_mul_div]
  rw [rowAtoms,add_append,addUp_flat,← range_list,one_term,
    mul_comm (2:ℤ) (factor l),mul_assoc (factor l),factor_term p A l _ _ _ _ he]
  simp only [one_term,pair_price,Int.cast_mul,Int.cast_ofNat]
  ring

def price (p : ℝ) (A : Set Torus) (l : ℕ) :=
  trace 19 (parityMatrix l) (full p A l) - trace 19 (degreeMatrix l) (full p A l) -
    derivativeCost p A l

theorem degree_price (p : ℝ) (A : Set Torus) (l : ℕ) :
    addUp (momentOf p A) (degreeAtoms l) = price p A l := by
  have he (t : ℝ) : (Atom.square l).eval t = slope l t * slope l t := by rw [Atom.eval,sq]
  rw [degreeAtoms,add_append,addUp_flat,← range_list,addUp,addUp,add_zero,
    factor_term p A l _ _ _ _ he]
  simp only [row_price, Finset.sum_sub_distrib]
  rw [lower_sum _ (pair_sym p A l)]
  simp only [pairPrice,Finset.sum_sub_distrib,price,trace,derivativeCost]
  ring

theorem total_price (p : ℝ) (A : Set Torus) :
    shellCost p A = ∑ l ∈ Finset.range 135, price p A l := by
  have he (s : List (List (List Term))) :
      addUp (addUp (addUp (momentOf p A))) s = addUp (addUp (momentOf p A)) s.flatten := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      rw [List.flatten_cons,addUp,ih]
      simp only [addUp_list,List.map_append,List.sum_append]
  rw [shellCost,he,shell_eq,collection,addUp_list,List.map_map,range_list]
  simp only [Function.comp_def,degree_price]

end Track175.ScalarBook
