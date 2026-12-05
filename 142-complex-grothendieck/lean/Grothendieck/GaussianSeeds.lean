import Grothendieck.GridBox
import Grothendieck.RadialMoments

open Finset
namespace Grothendieck.Radial

structure SeedState where
  term : GridBox
  exponential : GridBox
  primitive : GridBox

/-- All values are integers on the same grid. The last field accumulates the
primitive divided by the radius, before the final multiplication. -/
def seedState (g i unit : ℕ) : ℕ → SeedState
  | 0 => ⟨GridBox.exactInt g 1,GridBox.exactInt g 0,GridBox.exactInt g 0⟩
  | k+1 =>
    let t := seedState g i unit k
    ⟨t.term.scale (-(i:ℤ)^2) ((k+1:ℤ)*unit^2),t.exponential.add t.term,
      t.primitive.add (t.term.scale 1 (2*k+1))⟩

private noncomputable def seriesTerm (r : ℝ) (k : ℕ) : ℝ := (-r^2)^k/k.factorial

private theorem seed_terms (g i unit : ℕ) (hu : 0<unit) (n : ℕ) :
    let r : ℝ := i/unit
    let s := seedState g i unit n
    s.term.Contains g (seriesTerm r n) ∧
    s.exponential.Contains g (∑ k∈range n, seriesTerm r k) ∧
    s.primitive.Contains g (∑ k∈range n, seriesTerm r k/(2*k+1)) := by
  let r : ℝ := i/unit
  induction n with
  | zero => simp [seedState,seriesTerm,GridBox.Contains,GridBox.exactInt]
  | succ k ih =>
    obtain ⟨ht,he,hp⟩ := ih
    simp only [seedState,Finset.sum_range_succ]
    refine ⟨?_,GridBox.add_contains he ht,GridBox.add_contains hp ?_⟩
    · have h := GridBox.scale_contains ht (-(i:ℤ)^2) ((k+1:ℤ)*unit^2) (by exact_mod_cast Nat.mul_pos (Nat.succ_pos k) (pow_pos hu 2))
      convert! h using 1
      unfold seriesTerm
      push_cast
      rw [pow_succ,Nat.factorial_succ]
      push_cast
      field_simp
    · have h := GridBox.scale_contains ht 1 (2*k+1) (by positivity)
      convert! h using 1
      push_cast; ring

private theorem center_zero (r : ℚ) (n : ℕ) :
    (center 0 r 0 n:ℝ) = r*(∑ k∈range n, seriesTerm r k/(2*k+1)) := by
  unfold center seriesTerm
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [zero_add,zero_pow (by omega : 2*k+1≠0),sub_zero]
  rw [pow_succ (r:ℝ) (2*k),neg_pow ((r:ℝ)^2),← pow_mul]
  ring


private theorem term_error {r : ℝ} (n : ℕ) (hn : 2*r^2≤n+1) :
    |Real.exp (-r^2)-∑ k∈range n,seriesTerm r k|≤2*|seriesTerm r n| := by
  have hh : ‖((-(r^2):ℝ):ℂ)‖=r^2 := by simp
  have ht := Complex.exp_bound' (x:=((-(r^2):ℝ):ℂ)) (n:=n) (by
    rw [hh,div_le_iff₀ (by positivity)]
    push_cast; linarith)
  rw [hh] at ht
  norm_cast at ht
  rw [mul_comm (2:ℝ)]
  simpa only [seriesTerm,abs_div,abs_pow,abs_neg,abs_of_nonneg (sq_nonneg r),
    Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ)≤n.factorial by positivity)] using ht

def SeedState.spread (s : SeedState) : ℤ := 2*max s.term.lower.natAbs s.term.upper.natAbs

private theorem spread_bound (s : SeedState) (g : ℕ) {x : ℝ} (ht : s.term.Contains g x) :
    (g:ℝ)*(2*|x|)≤s.spread := by
  have hu : (s.term.upper:ℝ)≤max s.term.lower.natAbs s.term.upper.natAbs := by
    have hh : s.term.upper≤(max s.term.lower.natAbs s.term.upper.natAbs:ℕ) := by omega
    simpa only [Int.cast_natCast] using (Int.cast_le (R:=ℝ)).2 hh
  have hl : -(s.term.lower:ℝ)≤max s.term.lower.natAbs s.term.upper.natAbs := by
    have hh : -s.term.lower≤(max s.term.lower.natAbs s.term.upper.natAbs:ℕ) := by omega
    simpa only [Int.cast_neg,Int.cast_natCast] using (Int.cast_le (R:=ℝ)).2 hh
  have hh : |(g:ℝ)*x|≤max s.term.lower.natAbs s.term.upper.natAbs :=
    abs_le.mpr ⟨by linarith [ht.1],ht.2.trans hu⟩
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg g)] at hh
  change _≤((2*((max s.term.lower.natAbs s.term.upper.natAbs:ℕ):ℤ):ℤ):ℝ)
  rw [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  linarith

def widen (a : GridBox) (w : ℤ) : GridBox := ⟨a.lower-w,a.upper+w⟩

private theorem widen_contains {v : GridBox} {g : ℕ} {x y : ℝ} {w : ℤ}
    (h : v.Contains g x) (he : (g:ℝ)*|y-x|≤w) : (widen v w).Contains g y := by
  have he' : |(g:ℝ)*y-g*x|≤w := by rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg g)]; exact he
  obtain ⟨hl,hu⟩ := abs_le.mp he'
  unfold GridBox.Contains widen
  push_cast
  constructor <;> linarith [h.1,h.2]

def expSeed (g i unit n : ℕ) : GridBox :=
  let s := seedState g i unit n
  widen s.exponential s.spread

def primitiveSeed (g i unit n : ℕ) : GridBox :=
  let s := seedState g i unit n
  (widen s.primitive s.spread).scale i unit

theorem expSeed_contains (g i unit n : ℕ) (hu : 0<unit) (hn : 2*((i:ℝ)/unit)^2≤n+1) :
    (expSeed g i unit n).Contains g (Real.exp (-((i:ℝ)/unit)^2)) := by
  obtain ⟨ht,he,_⟩ := seed_terms g i unit hu n
  exact widen_contains he ((mul_le_mul_of_nonneg_left (term_error n hn) (Nat.cast_nonneg g)).trans (spread_bound _ g ht))

theorem primitiveSeed_contains (g i unit n : ℕ) (hu : 0<unit) (hn : 2*((i:ℝ)/unit)^2≤n+1) :
    (primitiveSeed g i unit n).Contains g (moment 0 ((i:ℝ)/unit) 0) := by
  by_cases hi : i=0
  · subst i; simp [primitiveSeed,GridBox.scale,GridBox.Contains,moment]
  let r : ℚ := i/unit
  have hr : 0<(r:ℝ) := by dsimp [r]; push_cast; positivity
  have hr' : 0<r := by exact_mod_cast hr
  have hnr : 2*r^2≤n+1 := by
    apply (Rat.cast_le (K:=ℝ)).1
    simpa [r] using hn
  obtain ⟨ht,_,hp⟩ := seed_terms g i unit hu n
  let S := ∑ k∈range n, seriesTerm (r:ℝ) k/(2*k+1)
  have hc := moment_enclosure (a:=0) (b:=r) (by decide) hr'.le 0 n hnr
  rw [center_zero,Rat.cast_zero] at hc
  change |moment 0 r 0-(r:ℝ)*S|≤_ at hc
  have herr : |moment 0 r 0/(r:ℝ)-S|≤2*|seriesTerm r n| := by
    rw [show moment 0 r 0/(r:ℝ)-S=(moment 0 r 0-(r:ℝ)*S)/(r:ℝ) by field_simp,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    convert! hc using 1
    simp only [radius,seriesTerm,abs_div,abs_pow,abs_neg,abs_of_nonneg (sq_nonneg (r:ℝ)),
      abs_of_nonneg (show (0:ℝ)≤n.factorial by positivity),pow_zero,one_mul,sub_zero,Rat.cast_mul,
      Rat.cast_pow,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    ring
  have he (k : ℕ) : seriesTerm ((i:ℝ)/unit) k=seriesTerm (r:ℝ) k := by simp [r]
  simp_rw [he] at hp ht
  have hw := widen_contains hp ((mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg g)).trans (spread_bound _ g ht))
  have hv := GridBox.scale_contains hw (i:ℤ) unit (by exact_mod_cast hu)
  convert! hv using 1
  push_cast
  change _=((i:ℝ)/unit)*(moment 0 r 0/(r:ℝ))
  rw [← show (r:ℝ)=(i:ℝ)/unit by simp [r]]
  field_simp

end Grothendieck.Radial
