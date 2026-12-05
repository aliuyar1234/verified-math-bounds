import ReedConjecture.Lanes
namespace Reed.Lanes

def scaledTarget (w : Witness) (t : Rat) := t*w.unit*(10^10:Rat)
def termsOf (sizes : Packed) (w : Witness) (t : Rat) : Terms :=
  (sizes,-(scaledTarget w t).num) :: (scaledTerms w).map (fun (p,k) => (p,k.num))

def packedLoop (ts : Terms) (base : Nat) :=
  ts.foldl (fun (b : Int) (p,k) => b+k*((p.bits:Int)-(p.offset:Int)*ones)) (Int.ofNat (base*ones))

private theorem sumLoop {A} (f : A → Int) (ls : List A) (z : Int) :
    ls.foldl (fun t x => t+f x) z = z + sumI ls f := by
  induction ls generalizing z with
  | nil => simp [sumI]
  | cons a ls ih => simp only [List.foldl_cons,sumI,List.foldr_cons]; rw [ih]; grind [sumI]

private theorem magnitudeLoop (ts : Terms) (z : Nat) :
    ts.foldl (fun b (p,k) => b+(2^p.width+p.offset)*k.natAbs) z = z + amplitude ts := by
  induction ts generalizing z with
  | nil => simp [amplitude]
  | cons q ts ih =>
    obtain ⟨p,k⟩ := q
    simp only [List.foldl_cons,amplitude,List.map_cons,List.sum_cons]
    rw [ih]; simp only [amplitude]; omega

theorem packed_at_zero (ts : Terms) (base : Nat) : packedLoop ts base = evalStage ts base 0 := by
  simp only [packedLoop,evalStage,up,Nat.pow_zero,Nat.div_one]
  exact sumLoop _ _ _

structure Accepted (ts : Terms) (strict : Bool) : Prop where
  valid : ∀ q ∈ ts, q.1.valid = true
  small : 1 + amplitude ts < bias
  positive : 0 ≤ packedLoop ts (bias-strict.toNat)
  high : (packedLoop ts (bias-strict.toNat)).toNat &&& (bias*ones) = bias*ones
  tight : strict = false → ∃ i : Fin 156,
    digit (packedLoop ts (bias-strict.toNat)).toNat i = bias

theorem accepted_of_check (sizes : Packed) (w : Witness) (t : Rat) (strict : Bool)
    (ok : checkCoefficients sizes w t strict = true) :
    w.unit ≠ 0 ∧ weightSum w = 10^10 ∧ (scaledTarget w t).den = 1 ∧
    ((scaledTerms w).all fun (_,k) => k.den == 1) = true ∧ Accepted (termsOf sizes w t) strict := by
  unfold checkCoefficients at ok
  simp only [Id.run,pure] at ok
  split at ok
  next => contradiction
  next init =>
    split at ok
    next => contradiction
    next bounds =>
      split at ok
      next => contradiction
      next integral =>
        split at ok
        next => contradiction
        next limit =>
          simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.or_eq_true] at ok
          simp at init bounds integral
          obtain ⟨s0,sw⟩ := init
          obtain ⟨cols,sz⟩ := bounds
          obtain ⟨⟨positive,high⟩,tight⟩ := ok
          refine ⟨s0,sw,integral,List.all_eq_true.mpr (fun (p,k) hx => by simpa using (cols p k hx).2),?_⟩
          constructor
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact sz
            · obtain ⟨⟨p,k⟩,hk,rfl⟩ := List.mem_map.mp hq
              exact (cols p k hk).1
          · change ¬ (termsOf sizes w t).foldl _ 1 ≥ bias at limit
            rw [magnitudeLoop] at limit
            omega
          · exact positive
          · exact high
          · intro h
            rcases tight with contra | ht
            · simp [h] at contra
            · obtain ⟨i,hi,e⟩ := List.any_eq_true.mp ht
              refine ⟨⟨i,List.mem_range.mp hi⟩,?_⟩
              rw [digit_shift]
              unfold packedLoop termsOf scaledTarget
              exact beq_iff_eq.mp e

theorem Accepted.bounds {ts : Terms} {strict : Bool} (ok : Accepted ts strict) (i : Fin 156) :
    0 ≤ ((bias-strict.toNat:Nat):Int)+linear ts i ∧
    ((bias-strict.toNat:Nat):Int)+linear ts i < radix := by
  have B := linear_bound ts ok.valid i
  have sm := ok.small
  have base : radix = 2*bias := by decide +kernel
  have : 1 < bias := by decide
  have h := Int.natAbs_eq (linear ts i)
  cases strict <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.sub_zero] <;> omega

theorem Accepted.scalar {ts : Terms} {strict : Bool} (ok : Accepted ts strict) (i : Fin 156) :
    (strict.toNat:Int) ≤ linear ts i := by
  let z := packedLoop ts (bias-strict.toNat)
  have hz : (z.toNat:Int) = z := Int.toNat_of_nonneg ok.positive
  have bound : bias < radix := by decide
  have high := congrArg (fun x => digit x i.val) ok.high
  change digit (z.toNat &&& (bias*ones)) i = digit (bias*ones) i at high
  rw [digit_and,mask_digit bound] at high
  have hle : bias ≤ digit z.toNat i := high ▸ Nat.and_le_left
  have scalar := int_digit ts (bias-strict.toNat) ok.bounds i
  rw [← packed_at_zero] at scalar
  change z / (radix:Int)^i.val % radix = _ at scalar
  rw [← hz] at scalar
  have same : ((digit z.toNat i:Int)) = (z.toNat:Int)/(radix:Int)^i.val%radix := by
    simp only [digit,up,Int.natCast_emod,Int.natCast_ediv,Int.natCast_pow]
  rw [← same] at scalar
  have : 1 ≤ bias := by decide
  cases strict <;> simp_all only [Bool.toNat_false,Bool.toNat_true,Nat.sub_zero] <;> omega
end Reed.Lanes
