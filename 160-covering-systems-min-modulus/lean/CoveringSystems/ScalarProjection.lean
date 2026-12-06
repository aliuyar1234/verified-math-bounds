import CoveringSystems.AtomTrace

namespace CoveringSystems.HeightAtoms
open DivisorModel PrimeStage

def value (pre : List PrimeStage) (f : Nat → Rat) := expectation pre (fun ds => f ds.length) [1]

private theorem expect_mass (pre : List PrimeStage) (law : List (α × Rat)) (f : α → List Nat → Rat) :
    expectation pre (fun ds => mass law (fun a => f a ds)) [1] =
      mass law (fun a => expectation pre (f a) [1]) := by
  induction law with
  | nil => exact expectation_constant ..
  | cons z zs ih =>
    simp only [mass]; rw [expectation_add,ih]
    simp only [Rat.mul_comm z.2,expectation_scale]

theorem value_step (pre : List PrimeStage) (b : PrimeStage) (f : Nat → Rat) :
    value (pre++[b]) f=mass (Exponent.law b.u (Fibre.cap b.δ) b.depth)
      (fun e => value pre (fun n => f (n*(e+1)))) := by
  unfold value; rw [expectation_concat]
  let m := Exponent.law b.u (Fibre.cap b.δ) b.depth
  let g (e : Nat) (ds : List Nat) := f (ds.length*(e+1))
  have eq (xs : List Nat) : expectation [b] (fun ds => f ds.length) xs=mass m (fun e => g e xs) := by
    rw [expectation_step]; apply mass_congr
    intro e; change f (extend b.prime xs e).length=_; rw [length_extend]
  rw [funext eq]; exact expect_mass pre m g

theorem convolution (pre suff : List PrimeStage) (f : Nat → Rat) :
    value (pre++suff) f=value suff (fun d => value pre (fun h => f (h*d))) := by
  suffices H : ∀ (xs : List PrimeStage) (f : Nat → Rat),
      value (pre++xs.reverse) f=value xs.reverse (fun d => value pre (fun h => f (h*d))) by
    simpa using H suff.reverse f
  intro xs
  induction xs with
  | nil => intro f; simp [value,expectation]
  | cons b bs ih =>
    intro f
    rw [List.reverse_cons,← List.append_assoc,value_step,value_step]
    apply mass_congr
    intro e
    rw [ih]
    simp only [Nat.mul_assoc]

theorem value_nonneg (pre : List PrimeStage) (f : Nat → Rat) (h : ∀ n, 0≤f n) :
    0≤value pre f := by
  have H := expectation_ordered pre (ds:=[1]) (by simp) (f:=fun _ => 0)
    (g:=fun ds => f ds.length) (fun ds _ => h ds.length)
  rwa [expectation_constant] at H

private theorem sum_scale_right (xs : List α) (f : α → Rat) (r : Rat) :
    (xs.map (fun x => f x*r)).sum=(xs.map f).sum*r := by
  induction xs with
  | nil => simp [Rat.zero_mul]
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Rat.add_mul]

private theorem finite_atoms (pre : List PrimeStage) (hs : List Nat) (distinct : hs.Nodup)
    (f : Nat → Rat) :
    (hs.map (fun h => probability pre h*f h)).sum=value pre (fun n => if n∈hs then f n else 0) := by
  induction hs with
  | nil => simp [value,expectation_constant]
  | cons a hs ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp distinct
    have split (n : Nat) : (if n∈a::hs then f n else 0)=
        flag (decide (n=a))*f a+(if n∈hs then f n else 0) := by
      by_cases h : n=a
      · subst n; simp [flag,absent,Rat.add_zero]
      · simp [h,flag,Rat.zero_add]
    rw [List.map_cons,List.sum_cons,ih nd]
    simp only [split,value,probability,expectation_add,expectation_scale]

theorem subset_sum (pre : List PrimeStage) (hs : List Nat) (distinct : hs.Nodup)
    (f : Nat → Rat) (nonneg : ∀ n, 0≤f n) :
    (hs.map (fun h => probability pre h*f h)).sum≤value pre f := by
  rw [finite_atoms pre hs distinct]
  apply expectation_ordered pre (by simp)
  intro ds _; change (if ds.length∈hs then f ds.length else 0)≤f ds.length
  split <;> first | exact Rat.le_refl | exact nonneg _

/-- A lower size-biased histogram can be integrated against any nonnegative
price. Index uniqueness prevents paying twice for the same height. -/
theorem weighted_integral (pre : List PrimeStage) (idx : List Nat) (h w : Nat → Nat)
    (distinct : (idx.map h).Nodup) (valid : ∀ i ∈ idx, (w i : Rat)≤(FixedLaw.scale : Rat)*(h i : Rat)*probability pre (h i))
    (p : Nat → Rat) (nonneg : ∀ n, 0≤p n) :
    (idx.map (fun i => (w i : Rat)*p (h i))).sum ≤
      (FixedLaw.scale : Rat)*value pre (fun n => (n : Rat)*p n) := by
  let f (n : Nat) := (n : Rat)*p n
  have hi := subset_sum pre (idx.map h) distinct f (fun n => Rat.mul_nonneg Rat.natCast_nonneg (nonneg n))
  have scale := Rat.mul_le_mul_of_nonneg_left hi (Rat.natCast_nonneg (a:=FixedLaw.scale))
  refine Rat.le_trans ?_ scale
  rw [List.map_map,← FixedLaw.sum_scale]
  apply FixedLaw.sum_bound
  intro i hi
  have H := Rat.mul_le_mul_of_nonneg_right (valid i hi) (nonneg (h i))
  dsimp only [Function.comp_apply,f]; grind only

/-- Multiplication by a retained independent height d converts the
conditional minimum at t/d into the minimum at t. -/
theorem minimum_projection (pre suff : List PrimeStage) {t : Rat} (ht : 0≤t)
    (idx : List Nat) (h w : Nat → Nat) (distinct : (idx.map h).Nodup)
    (valid : ∀ i ∈ idx, (w i : Rat)≤(FixedLaw.scale : Rat)*(h i : Rat)*probability suff (h i)) :
    (idx.map (fun i => (w i : Rat)*value pre (fun n => min (n : Rat) (t/(h i : Rat))))).sum ≤
      (FixedLaw.scale : Rat)*value (pre++suff) (fun n => min (n : Rat) t) := by
  let f (d : Nat) := value pre (fun n => min (n : Rat) (t/(d : Rat)))
  have nonneg (d : Nat) : 0≤f d := by
    apply value_nonneg; intro n
    have hinv : 0 ≤ (d : Rat)⁻¹ := by
      by_cases hz : d=0
      · subst d; decide +kernel
      · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))
    have H := Rat.mul_nonneg ht hinv
    have := Rat.natCast_nonneg (a:=n)
    change 0 ≤ min _ (t*(d : Rat)⁻¹); grind
  have I := weighted_integral suff idx h w distinct valid f nonneg
  apply Rat.le_trans I
  rw [convolution]; apply Rat.mul_le_mul_of_nonneg_left _ (Rat.natCast_nonneg (a:=FixedLaw.scale))
  apply expectation_ordered suff (by simp)
  intro xs _
  let d := xs.length
  change (d : Rat)*f d ≤ value pre (fun n => min ((n*d : Nat) : Rat) t)
  rw [Rat.mul_comm (d : Rat)]
  unfold f value; rw [← expectation_scale]
  apply expectation_ordered pre (by simp)
  intro ds _
  change min (ds.length : Rat) (t/(d : Rat))*(d : Rat)≤min ((ds.length*d : Nat) : Rat) t
  by_cases zero : d=0
  · simp [zero,Rat.mul_zero]; grind
  · have hd : 0<(d : Rat) := Rat.natCast_pos.mpr (by omega)
    have div := Rat.div_mul_cancel (a:=t) (Rat.ne_of_gt hd)
    have L := Rat.mul_le_mul_of_nonneg_right (show min (ds.length : Rat) (t/(d : Rat)) ≤ (ds.length : Rat) by grind) (Rat.le_of_lt hd)
    have R := Rat.mul_le_mul_of_nonneg_right (show min (ds.length : Rat) (t/(d : Rat)) ≤ t/(d : Rat) by grind) (Rat.le_of_lt hd)
    rw [Rat.natCast_mul]; grind

end CoveringSystems.HeightAtoms
