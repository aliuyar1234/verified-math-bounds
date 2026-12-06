import CoveringSystems.NinePrimes

namespace CoveringSystems.DivisorModel
open PrimeStage

/-- Two divisors at the top of a smooth integer. This property persists as each
old prime is inserted, provided its size is at most B. -/
def neighbour (B n : Nat) (ds : List Nat) : Prop :=
  n ∈ ds ∧ (n=1 ∨ ∃ d ∈ ds, d < n ∧ n ≤ d*B)

private theorem neighbour_step {B n : Nat} {ds : List Nat} (hn : 0 < n) (h : neighbour B n ds)
    (b : PrimeStage) (hb : b.prime ≤ B) (e : Nat) :
    neighbour B (n*b.prime^e) (extend b.prime ds e) := by
  refine ⟨extended_member h.1 _ _,?_⟩
  cases e with
  | zero => simpa [extend] using h.2
  | succ e =>
    let z := n*b.prime^e
    have hz : z ∈ extend b.prime ds e := extended_member h.1 _ _
    have hl := Nat.mul_pos hn (Nat.pow_pos (n := e) (by have := b.oneLt; omega : 0 < b.prime))
    have less : z < z*b.prime := by simpa using Nat.mul_lt_mul_of_pos_left b.oneLt hl
    have upper := Nat.mul_le_mul_left z hb
    refine Or.inr ⟨z,List.mem_append_left _ hz,?_,?_⟩
    · simpa [z,Nat.pow_succ,Nat.mul_assoc] using less
    · simpa [z,Nat.pow_succ,Nat.mul_assoc] using upper

private theorem two_terms (f : Nat → Rat) (hf : ∀ x, 0 ≤ f x) {x y : Nat} (hne : x ≠ y)
    (ds : List Nat) (hx : x ∈ ds) (hy : y ∈ ds) : f x+f y ≤ linearValue f ds := by
  have one (q : Nat) (xs : List Nat) (hq : q ∈ xs) : f q ≤ linearValue f xs := by
    induction xs with
    | nil => simp at hq
    | cons a xs ih =>
      have h := weight_nonneg xs f hf
      rcases List.mem_cons.mp hq with he | he
      · subst a; simp only [linearValue,List.map_cons,List.sum_cons]; grind only
      · have := ih he; have := hf a; simp only [linearValue,List.map_cons,List.sum_cons] at *; grind only
  induction ds with
  | nil => simp at hx
  | cons a ds ih =>
    simp only [linearValue,List.map_cons,List.sum_cons] at *
    rcases List.mem_cons.mp hx with h1 | h1 <;> rcases List.mem_cons.mp hy with h2 | h2
    · exact False.elim (hne (h1.trans h2.symm))
    · subst a; have := one y ds h2; grind only
    · subst a; have := one x ds h1; grind only
    · have := ih h1 h2; have := hf a; grind only

theorem two_divisor_price (pre : List PrimeStage) (b : PrimeStage) {B : Nat}
    (prior : ∀ r ∈ pre, r.prime ≤ B) (small : 1 < smallLimit b * B) (bound : smallLimit b*B ≤ 13225)
    (hB : 0 < B) (cap : b.δ ≤ 2*inverseGap b) (depth : ∀ r ∈ pre, 14 ≤ r.depth) :
    expectation pre (priced b) [1] ≤ (((pre.map firstFactor).prod*inverseGap b -
      divisorFold (smallLimit b) (deficit b) pre 1)-b.δ+
      atomFold (smallLimit b*B) (shortfall b) pre 1 [1])*Fibre.cap b.δ := by
  have hs (ds n) (h : neighbour B n ds) (hl : smallLimit b*B ≤ n) : shortfall b ds=0 := by
    rcases h with ⟨hn,rfl | ⟨d,hd,hdn,hscale⟩⟩
    · omega
    · have hsmall : smallLimit b ≤ d := Nat.le_of_mul_le_mul_right (Nat.le_trans hl hscale) hB
      have hh := two_terms (idealColumn b) (ideal_nonneg b) (Nat.ne_of_lt hdn) ds hd hn
      rw [ideal_full b hsmall,ideal_full b (Nat.le_trans hsmall (Nat.le_of_lt hdn))] at hh
      unfold shortfall; grind
  have he := atomFold_invariant pre (shortfall b) (neighbour B)
    (fun r hr _ _ hn h e => neighbour_step hn h r (prior r hr) e) bound hs depth [1] 1 (by decide)
    (show neighbour B 1 [1] from ⟨by simp,Or.inl rfl⟩)
  apply price_with_shortfall _ _ _ depth
  rw [he]; exact Rat.le_refl

end CoveringSystems.DivisorModel

namespace CoveringSystems.Early
open DivisorModel

def prime29 : PrimeStage := ⟨29,by decide,0,211/10000,by decide +kernel,by decide +kernel⟩
def prime31 : PrimeStage := ⟨31,by decide,0,388/10000,by decide +kernel,by decide +kernel⟩
def ten := initial++[prime29]

def price31 : Rat := (((ten.map firstFactor).prod*inverseGap prime31 -
  divisorFold (smallLimit prime31) (deficit prime31) ten 1)-prime31.δ+
  atomFold (smallLimit prime31*29) (shortfall prime31) ten 1 [1])*Fibre.cap prime31.δ

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem price29_dyadic : earlyPrice initial prime29 * 2^54 ≤ 423041225056243 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem price31_dyadic : price31 * 2^54 ≤ 435131375947915 := by decide +kernel

private theorem prefix_depth {H : Nat} (hH : 14 ≤ H) (pre : List PrimeStage) :
    ∀ b ∈ pre.map (resetDepth H), 14 ≤ b.depth := by
  intro b hb
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hb
  exact hH

theorem ten_prime_bound {H : Nat} (hH : 14 ≤ H) :
    scalarCost 13225 (R4.finiteStages 29 H) [1]*2^54 ≤ 2262633132338570 := by
  let b := resetDepth H prime29
  let pre := initial.map (resetDepth H)
  have he : R4.finiteStages 29 H = pre++[b] := by rfl
  have nine := nine_prime_bound hH
  change scalarCost 13225 pre [1]*2^54 ≤ _ at nine
  have stage := expected_early_price pre b (by change prime29.δ ≤ inverseGap prime29; decide +kernel) (prefix_depth hH _)
  have hr : earlyPrice pre b = earlyPrice initial prime29 := price_reset H initial prime29
  rw [hr] at stage
  have hsc := Rat.mul_le_mul_of_nonneg_right stage (by decide +kernel : (0 : Rat) ≤ 2^54)
  have hh := price29_dyadic
  rw [he,scalar_append,show scalarCost 13225 [b]=priced b from funext (scalar_single b)]
  grind only

theorem eleven_prime_bound {H : Nat} (hH : 14 ≤ H) :
    scalarCost 13225 (R4.finiteStages 31 H) [1]*2^54 ≤ 2697764508286485 := by
  let b := resetDepth H prime31
  let pre := ten.map (resetDepth H)
  have he : R4.finiteStages 31 H = pre++[b] := by rfl
  have hten := ten_prime_bound hH
  change scalarCost 13225 pre [1]*2^54 ≤ _ at hten
  have hp : ten.all (fun r => decide (r.prime ≤ 29))=true := by decide +kernel
  have hpre : ∀ r ∈ pre, r.prime ≤ 29 := by
    intro r hr
    obtain ⟨r0,hr0,rfl⟩ := List.mem_map.mp hr
    exact of_decide_eq_true (List.all_eq_true.mp hp r0 hr0)
  have stage := two_divisor_price pre b hpre (by change 1 < smallLimit prime31*29; decide +kernel)
    (by change smallLimit prime31*29 ≤ 13225; decide +kernel) (by decide)
    (by change prime31.δ ≤ 2*inverseGap prime31; decide +kernel) (prefix_depth hH _)
  simp only [pre,List.map_map,fold_reset,atom_reset] at stage
  change expectation pre (priced b) [1] ≤ price31 at stage
  have hsc := Rat.mul_le_mul_of_nonneg_right stage (by decide +kernel : (0 : Rat) ≤ 2^54)
  have hh := price31_dyadic
  rw [he,scalar_append,show scalarCost 13225 [b]=priced b from funext (scalar_single b)]
  grind only

end CoveringSystems.Early
