import CoveringSystems.FirstMoment

namespace CoveringSystems.DivisorModel
open PrimeStage

def linearValue (f : Nat → Rat) (ds : List Nat) := (ds.map f).sum

private theorem linear_append (f : Nat → Rat) (xs ys : List Nat) :
    linearValue f (xs++ys) = linearValue f xs + linearValue f ys := by
  induction xs with
  | nil => simp [linearValue,Rat.zero_add]
  | cons x xs ih => simp only [List.cons_append,linearValue,List.map_cons,List.sum_cons] at ih ⊢
                    rw [ih,Rat.add_assoc]

private theorem linear_add (f g : Nat → Rat) (xs : List Nat) :
    linearValue (fun d => f d + g d) xs = linearValue f xs + linearValue g xs := by
  induction xs with
  | nil => simp [linearValue,Rat.add_zero]
  | cons x xs ih => simp only [linearValue,List.map_cons,List.sum_cons] at ih ⊢; grind only

private theorem linear_integral (μ : List (α × Rat)) (f : α → Nat → Rat) (ds : List Nat) :
    mass μ (fun v => linearValue (f v) ds) = linearValue (fun d => mass μ (fun v => f v d)) ds := by
  induction ds with
  | nil =>
    simpa [linearValue,Rat.mul_zero] using mass_mul_right μ (fun _ => 1) 0
  | cons d ds ih => simp only [linearValue,List.map_cons,List.sum_cons,mass_add] at ih ⊢; rw [ih]

def series (f : Nat → Rat) : Nat → Rat
  | 0 => f 0
  | n+1 => series f n+f (n+1)

theorem extended_linear (f : Nat → Rat) (p : Nat) (ds : List Nat) (v : Nat) :
    linearValue f (extend p ds v) = linearValue (fun d => series (fun e => f (d*p^e)) v) ds := by
  induction v with
  | zero => simp [extend,series]
  | succ v ih =>
    rw [extend,linear_append,ih]
    simp only [series,linearValue,List.map_map,Function.comp_def]
    exact (linear_add _ _ _).symm

private theorem series_supported (f : Nat → Rat) (L : Nat) (support : ∀ e, L < e → f e=0) (v : Nat) :
    series f v = series (fun e => if e ≤ v then f e else 0) L := by
  suffices hh : ∀ n m, n ≤ m → series (fun e => if e≤n then f e else 0) m = series f n by
    by_cases h : v ≤ L
    · exact (hh v L h).symm
    · have hp : ∀ e, e ≤ L → f e = if e ≤ v then f e else 0 := by intro e he; rw [ite_eq_left (by omega)]
      have eq (g t : Nat → Rat) (n : Nat) (he : ∀ e, e ≤ n → g e = t e) : series g n = series t n := by
        induction n with
        | zero => exact he 0 (Nat.le_refl _)
        | succ k ih => rw [series,series,ih (fun e h => he e (by omega)),he (k+1) (Nat.le_refl _)]
      have all : f = (fun e => if e ≤ L then f e else 0) := by
        funext e; split <;> first | rfl | exact support e (by omega)
      calc
        _ = series (fun e => if e ≤ L then f e else 0) v := congrArg (fun g => series g v) all
        _ = _ := (hh L v (by omega)).trans (eq _ _ _ hp)
  intro n m h
  induction m with
  | zero =>
    obtain rfl : n=0 := by omega
    simp [series]
  | succ m ih =>
    by_cases hm : n=m+1
    · subst n
      have hh (t : Nat) (ht : t ≤ m+1) : series (fun e => if e ≤ m+1 then f e else 0) t = series f t := by
        induction t with
        | zero => simp [series]
        | succ t it => rw [series,series,it (by omega),ite_eq_left ht]
      exact hh _ (Nat.le_refl _)
    · rw [series,ite_eq_right (by omega),Rat.add_zero,ih (by omega)]

def divisorWeight (b : PrimeStage) (e : Nat) := if e=0 then 1 else Fibre.cap b.δ*b.u^e

private theorem gated_mass (b : PrimeStage) {e : Nat} (he : e ≤ b.depth+1) (x : Rat) :
    mass (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun v => if e ≤ v then x else 0) = divisorWeight b e*x := by
  let μ := Exponent.law b.u (Fibre.cap b.δ) b.depth
  have hh (v : Nat) : (if e≤v then x else 0) = flag (decide (e≤v))*x := by
    by_cases h : e≤v <;> simp [h, flag,Rat.one_mul,Rat.zero_mul]
  rw [mass_congr _ hh,mass_mul_right]
  cases e with
  | zero => simp [flag,Exponent.law_total,divisorWeight,Rat.one_mul]
  | succ e => rw [Exponent.law_tail _ _ (by omega)]; rfl

theorem series_integral (b : PrimeStage) (f : Nat → Rat) (L : Nat) (depth : L ≤ b.depth+1)
    (support : ∀ e, L<e → f e=0) :
    mass (Exponent.law b.u (Fibre.cap b.δ) b.depth) (series f) =
      series (fun e => divisorWeight b e*f e) L := by
  rw [mass_congr _ (series_supported f L support)]
  induction L with
  | zero => exact gated_mass b (by omega : 0 ≤ b.depth+1) _
  | succ L ih =>
    have step : ∀ n, n ≤ L+1 →
        mass (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun v => series (fun e => if e≤v then f e else 0) n) =
          series (fun e => divisorWeight b e*f e) n := by
      intro n hn
      induction n with
      | zero => exact gated_mass b (by omega : 0 ≤ b.depth+1) _
      | succ n ih =>
        simp only [series, mass_add]; rw [ih (by omega),gated_mass _ (by omega)]
    exact step _ (Nat.le_refl _)

def divisorFold (limit : Nat) (f : Nat → Rat) : List PrimeStage → Nat → Rat
  | [], d => if limit ≤ d then 0 else f d
  | b::bs, d => if limit ≤ d then 0 else
    series (fun e => divisorWeight b e * divisorFold limit f bs (d*b.prime^e)) 14

private theorem divisorFold_support (f : Nat → Rat) (bs : List PrimeStage) {limit d : Nat} (h : limit ≤ d) :
    divisorFold limit f bs d = 0 := by cases bs <;> simp [divisorFold,h]

/-- A finitely supported sum over old divisors can be evaluated through divisibility
probabilities. The exponent cut is independent of the period and of the number of divisors. -/
theorem divisorFold_exact (bs : List PrimeStage) (f : Nat → Rat) {limit : Nat}
    (small : limit ≤ 13225) (support : ∀ d, limit ≤ d → f d=0)
    (depth : ∀ b ∈ bs, 14 ≤ b.depth+1) (ds : List Nat) (pos : ∀ d ∈ ds, 0 < d) :
    expectation bs (linearValue f) ds = linearValue (divisorFold limit f bs) ds := by
  induction bs generalizing ds with
  | nil =>
    change (ds.map f).sum = (ds.map _).sum
    congr 1; apply List.map_congr_left; intro d _
    unfold divisorFold; split <;> first | rfl | apply support; assumption
  | cons b bs ih =>
    have hb := depth b (by simp)
    have hl := fun q hq => depth q (List.mem_cons_of_mem _ hq)
    have hp : 0 < b.prime := by have := b.oneLt; omega
    let g := divisorFold limit f bs
    have hc (v : Nat) := (ih hl (extend b.prime ds v) (positive_extend hp pos v)).trans (extended_linear g b.prime ds v)
    rw [expectation_step,mass_congr _ hc,linear_integral]
    unfold linearValue; congr 1; apply List.map_congr_left
    intro d hd
    have hpow (e : Nat) (he : 14 < e) : limit ≤ d*b.prime^e := by
      have h := Nat.mul_le_mul (pos d hd) (Nat.le_trans (Nat.pow_le_pow_left b.oneLt 15) (Nat.pow_le_pow_right hp (by omega : 15 ≤ e)))
      simp only [Nat.one_mul] at h; exact Nat.le_trans small (Nat.le_trans (by decide : 13225 ≤ 2^15) h)
    rw [series_integral b _ 14 hb (fun e he => divisorFold_support _ _ (hpow e he))]
    change series (fun e => divisorWeight b e*g (d*b.prime^e)) 14 = if limit ≤ d then 0 else series (fun e => divisorWeight b e*g (d*b.prime^e)) 14
    split
    · rename_i h
      have hz (e : Nat) : divisorWeight b e*g (d*b.prime^e)=0 := by
        rw [show g (d*b.prime^e)=0 from divisorFold_support _ _
          (Nat.le_trans h (by simpa using Nat.mul_le_mul_left d (Nat.pow_pos (n := e) hp))),Rat.mul_zero]
      have hseries (n : Nat) : series (fun e => divisorWeight b e*g (d*b.prime^e)) n=0 := by
        induction n with
        | zero => exact hz 0
        | succ n ih => rw [series,ih,hz,Rat.add_zero]
      exact hseries _
    · rfl

end CoveringSystems.DivisorModel
