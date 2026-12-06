import CoveringSystems.LinearLaw

namespace CoveringSystems.DivisorModel
open PrimeStage

theorem extended_member {d : Nat} {ds : List Nat} (hd : d ∈ ds) (p e : Nat) :
    d*p^e ∈ extend p ds e := by
  cases e with
  | zero => simpa [extend] using hd
  | succ e => exact List.mem_append_right _ (List.mem_map.mpr ⟨d,hd,rfl⟩)

def atomFold (limit : Nat) (f : List Nat → Rat) : List PrimeStage → Nat → List Nat → Rat
  | [], n, ds => if limit ≤ n then 0 else f ds
  | b::bs, n, ds => if limit ≤ n then 0 else
    ((List.range 15).map (fun e => if limit ≤ n*b.prime^e then 0 else
      Exponent.atom b.u (Fibre.cap b.δ) e*atomFold limit f bs (n*b.prime^e) (extend b.prime ds e))).sum

private theorem atomFold_support (f : List Nat → Rat) (bs : List PrimeStage) {limit n : Nat} (h : limit ≤ n) (ds : List Nat) :
    atomFold limit f bs n ds = 0 := by cases bs <;> simp [atomFold,h]

/-- Sparse integration for a terminal payment that vanishes as soon as one divisor
reaches the threshold. Only small aligned atoms need to be evaluated. -/
theorem atomFold_invariant (bs : List PrimeStage) (f : List Nat → Rat) {limit : Nat} (good : Nat → List Nat → Prop)
    (step : ∀ b ∈ bs, ∀ n ds, 0 < n → good n ds → ∀ v, good (n*b.prime^v) (extend b.prime ds v))
    (small : limit ≤ 13225) (support : ∀ ds n, good n ds → limit ≤ n → f ds=0)
    (depth : ∀ b ∈ bs, 14 ≤ b.depth) (ds : List Nat) (n : Nat) (hn : 0 < n) (mem : good n ds) :
    expectation bs f ds = atomFold limit f bs n ds := by
  induction bs generalizing ds n with
  | nil => change f ds=if limit ≤ n then 0 else f ds; split <;> first | rfl | apply support ds n mem; assumption
  | cons b bs ih =>
    let g (v : Nat) := atomFold limit f bs (n*b.prime^v) (extend b.prime ds v)
    have hp : 0 < b.prime := by have := b.oneLt; omega
    have hc (v : Nat) := ih (fun q hq => step q (List.mem_cons_of_mem _ hq)) (fun q hq => depth q (List.mem_cons_of_mem _ hq)) (extend b.prime ds v) (n*b.prime^v)
      (Nat.mul_pos hn (Nat.pow_pos hp)) (step b (by simp) n ds hn mem v)
    rw [expectation_step,mass_congr _ hc]
    change mass (Exponent.law b.u (Fibre.cap b.δ) b.depth) g = _
    have hz (v : Nat) (hs : limit ≤ n*b.prime^v) : g v=0 := atomFold_support _ _ hs _
    by_cases h : limit ≤ n
    · rw [atomFold_support _ _ h]
      have hzero (v : Nat) : g v=0 := hz v (Nat.le_trans h (by simpa using Nat.mul_le_mul_left n (Nat.pow_pos (n := v) hp)))
      rw [mass_congr _ hzero]
      simpa only [Rat.mul_zero] using mass_mul_right (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun _ => 1) 0
    · have hbig (v : Nat) (hv : 15 ≤ v) : g v=0 := by
        apply hz
        have h1 := Nat.mul_le_mul hn (Nat.le_trans (Nat.pow_le_pow_left b.oneLt 15) (Nat.pow_le_pow_right hp hv))
        rw [Nat.one_mul] at h1
        exact Nat.le_trans small (Nat.le_trans (by decide : 13225 ≤ 2^15) h1)
      rw [Exponent.sparse_mass _ _ _ 15 (by have := depth b (by simp); omega) _ hbig]
      conv => rhs; rw [atomFold,ite_eq_right h]
      congr 1; apply List.map_congr_left; intro e _
      split <;> first | rfl | rename_i hs; rw [hz e hs,Rat.mul_zero]

theorem atomFold_exact (bs : List PrimeStage) (f : List Nat → Rat) {limit : Nat}
    (small : limit ≤ 13225) (support : ∀ ds n, n ∈ ds → limit ≤ n → f ds=0)
    (depth : ∀ b ∈ bs, 14 ≤ b.depth) (ds : List Nat) (n : Nat) (hn : 0 < n) (mem : n ∈ ds) :
    expectation bs f ds = atomFold limit f bs n ds :=
  atomFold_invariant bs f (fun n ds => n ∈ ds) (fun b _ _ _ _ h v => extended_member h b.prime v)
    small support depth ds n hn mem

end CoveringSystems.DivisorModel
