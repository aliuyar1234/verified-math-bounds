import CoveringSystems.BandParameters

namespace CoveringSystems.BandSieve
open DivisorModel PrimeStage PrimeIndex

private theorem multiply {a x b y : Rat} (ha : 0≤a) (xy : a≤x) (hb : 0≤b) (byy : b≤y) :
    a*b≤x*y :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right xy hb)
    (Rat.mul_le_mul_of_nonneg_left byy (Rat.le_trans ha xy))

private theorem power_mono {x y : Rat} (hx : 0≤x) (xy : x≤y) (k : Nat) : x^k≤y^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Rat.pow_succ,Rat.pow_succ]; exact multiply (Rat.pow_nonneg hx) ih hx xy

private theorem bernoulli {x : Rat} (hx : 0≤x) (n : Nat) : (1+x)^n*(1-(n:Rat)*x)≤1 := by
  induction n with
  | zero => simp; grind only
  | succ n ih =>
    have nn := Rat.mul_nonneg (Rat.pow_nonneg (n:=n) (show 0≤1+x by grind only)) (Rat.mul_nonneg
      (show 0≤(n:Rat)+1 by have := Rat.natCast_nonneg (a:=n); grind only) (Rat.pow_nonneg (n:=2) hx))
    simp only [Rat.natCast_add,Rat.natCast_ofNat,Rat.pow_succ]; grind only

def exceed (c l : Rat) (n : Nat) := (1-(n:Rat)*(c*(l-1)⁻¹))⁻¹

theorem band_errors {bs : List PrimeStage} {l h c : Rat} (r : Range bs l h c)
    (valid : 0<1-(bs.length:Rat)*(c*(l-1)⁻¹)) :
    let n := (bs.length:Rat)
    let M := exceed c l bs.length
    let A := n*(2*c*l⁻¹)
    let B := n*(3*c*(l⁻¹)^2)
    let C := n*(c*(l⁻¹)^3*(4+(l-1)⁻¹))
    exceptions (bs.map sizeLaw) 8 ≤ M*C + M*B^2/2 + M*A^9/(factorial 9:Rat) := by
  let laws := bs.map sizeLaw
  let M := exceed c l bs.length
  let u := l⁻¹
  let gap := (l-1)⁻¹
  let n := (bs.length:Rat)
  let A := n*(2*c*u)
  let B := n*(3*c*u^2)
  let C := n*(c*u^3*(4+gap))
  have lc := r.left
  have hc := Rat.le_of_lt r.positive
  have lpos : 0<l := by grind only
  have gap0 := Rat.le_of_lt (Rat.inv_pos.mpr (show 0<l-1 by have := r.aboveOne; grind only))
  have u0 := Rat.le_of_lt (Rat.inv_pos.mpr lpos)
  have nn := Rat.mul_nonneg hc gap0
  have pos (m : Law) (hm : m∈laws) : Positive m := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hm; exact sizeLaw_positive b
  have norm (m : Law) (hm : m∈laws) : 1≤total m := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hm; exact (size_total b).1
  have facts (b : PrimeStage) (hb : b∈bs) := r.stages b hb
  have bounds (b : PrimeStage) (hb : b∈bs) : b.u≤u ∧ inverseGap b≤gap := by
    have H := (facts b hb).1
    exact ⟨inv_order lpos H,inv_order (by have := r.aboveOne; grind only) (by grind only)⟩
  have product (xs : List PrimeStage) (sub : ∀ b∈xs,b∈bs) :
      ((xs.map sizeLaw).map total).prod≤(1+c*gap)^xs.length := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      have mem := sub b (by simp)
      have cap := (facts b mem).2.2.1
      have hh := (size_total b).2
      have h := Rat.mul_le_mul_of_nonneg_left (bounds b mem).2 hc
      unfold firstFactor at hh; rw [cap] at hh
      have grow : total (sizeLaw b)≤1+c*gap := by grind only
      have rest := ih (fun q hq => sub q (by simp [hq]))
      have high := Rat.mul_le_mul_of_nonneg_left rest (show 0≤total (sizeLaw b) by have := (size_total b).1; grind only)
      have last := Rat.mul_le_mul_of_nonneg_right grow (Rat.pow_nonneg (n:=xs.length) (show 0≤1+c*gap by grind only))
      simp only [List.map_cons,List.prod_cons,List.length_cons,Rat.pow_succ]; grind only
  have upper : (laws.map total).prod≤M := by
    have P := product bs (fun _ h => h)
    have ub := bernoulli nn bs.length
    apply Rat.le_trans P
    apply Rat.le_of_mul_le_mul_right _ valid
    unfold M exceed; rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt valid)]; exact ub
  have sums (f : Nat → Bool) (x : Rat) (edge : ∀ b∈bs, event (sizeLaw b) f≤x) :
      (laws.map (fun m => event m f)).sum≤n*x := by
    dsimp [laws]; rw [List.map_map]; exact sum_bound_at bs _ edge
  have factsAt (b : PrimeStage) (mem : b∈bs) := atPrime_facts b (facts b mem).2.2.2 (by
    rw [(facts b mem).2.2.1]; have := (facts b mem).1; grind only)
  have sum2 := sums (·==2) (2*c*u) (by
    intro b hb
    have L := (factsAt b hb).2.2.1; rw [(facts b hb).2.2.1] at L
    exact Rat.le_trans L (Rat.mul_le_mul_of_nonneg_left (bounds b hb).1 (by grind only)))
  have sum3 := sums (·==3) (3*c*u^2) (by
    intro b hb
    have L := (factsAt b hb).2.2.2.1; rw [(facts b hb).2.2.1] at L
    exact Rat.le_trans L (Rat.mul_le_mul_of_nonneg_left (power_mono (Rat.le_of_lt b.u_pos) (bounds b hb).1 2) (by grind only)))
  have sum4 := sums outside (c*u^3*(4+gap)) (by
    intro b hb
    have L := outside_weight b (facts b hb).2.2.2; rw [(facts b hb).2.2.1] at L
    have gapB := Rat.le_of_lt (inverseGap_pos b)
    have upperG := (bounds b hb).2
    exact Rat.le_trans L (multiply (Rat.mul_nonneg hc (Rat.pow_nonneg (Rat.le_of_lt b.u_pos)))
      (Rat.mul_le_mul_of_nonneg_left (power_mono (Rat.le_of_lt b.u_pos) (bounds b hb).1 3) hc)
      (by grind only) (by grind only)))
  have rare := many_events laws outside 1 pos norm upper sum4
  have twice := many_events laws (·==3) 2 pos norm upper sum3
  have many := many_events laws (·==2) 9 pos norm upper sum2
  change _ ≤ M*A^9 at many
  change _ ≤ M*B^2 at twice
  change _ ≤ M*C^1 at rare
  have n9 : ((factorial 9:Nat):Rat)=362880 := by decide +kernel
  have n2 : ((factorial 2:Nat):Rat)=2 := by decide +kernel
  have n1 : ((factorial 1:Nat):Rat)=1 := by decide +kernel
  rw [n9] at many; rw [n2] at twice; rw [n1,Rat.one_mul,Rat.pow_one] at rare
  change exceptions laws 8 ≤ M*C+M*B^2/2+M*A^9/(factorial 9:Rat)
  rw [n9]; unfold exceptions bad triples doubles
  grind only

end CoveringSystems.BandSieve
