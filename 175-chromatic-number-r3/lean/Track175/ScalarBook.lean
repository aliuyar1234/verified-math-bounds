module

public import Track175.Series
public import Track175.OccupiedCuts

@[expose] public section

/-! The scalar part of the dual certificate. Coefficients of the same
distance cancel exactly. No evaluation of real numbers is used in this
comparison. -/
namespace Track175.ScalarBook
open Record Record.Data Triangle Words Gram Occupation
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def D (d : ℕ) (c : ℤ) : Item := ((d,0,0),c)

def negate (q : Item) : Item := (q.1,-q.2)

def radii : List ℕ := [48,78,125,203,250,375,500,625,750,875,945,978,1010,1055,1125,1250,1375,1500,1000]

def rowAt (M : Elimination.Rows) (i j : ℕ) : ℤ :=
  (M[min i j]?.getD [])[max i j - min i j]?.getD 0

def radiusAt (i : ℕ) : ℕ := radii[i]?.getD 0

def covar (i : ℕ) : Item :=
  D (radiusAt i) (2*rowAt covariance i 18 + diagonal[i]?.getD 0 - 2*rowAt background i 20)

def parityRow (i j : ℕ) : List Item :=
  let e := rowAt evenTail i j
  let o := rowAt oddTail i j
  let r := radiusAt i
  let s := radiusAt j
  [D (r-s+(s-r)) ((e+o)/2), D (r+s) ((e-o)/2)]

def baseline : List Item :=
  D 0 (rowAt covariance 18 18 - 808473530) ::
    ((List.range 18).map covar ++
    (List.range 19).flatMap (fun i => (List.range 19).flatMap (parityRow i)))

def linear (d : ℕ) (c : ℤ) : List Item := [D 0 c,D d (-2*c),D (2*d) c]

def lines : List Item :=
  [D 920 47122990] ++ linear 2 7203030 ++ linear 3 1874961 ++ linear 5 2873223 ++
  linear 13 2511148505 ++ linear 14 1359694258

def upperLine (u : Upper) := D u.d u.w

def cutLine (c : Cut) : List Item :=
  let k := (c.mass:ℤ)
  if c.outside then [D 0 k, D c.v (-k), D c.w (-k), D c.z k, D c.a (-k)]
  else [D c.a k]

def scalarSheet := b000Terms ++ b001Terms

def getScalar : Term → Item
  | (.scalar d,c) => D d c
  | _ => D 0 0

def isScalar : Term → Bool
  | (.scalar _,_) => true
  | _ => false

def equation : List Item :=
  [D 0 (48250630394 - 124100000000), D 1000 (-3515182582761)] ++
    scalarSheet.map getScalar ++ baseline ++ lines ++
    uppers.map upperLine ++ cuts.flatMap cutLine

theorem scalar_shape : scalarSheet.all isScalar = true := by decide +kernel

theorem debit : settle 13 equation = true := by decide +kernel

theorem credit : settle 13 (equation.map negate) = true := by decide +kernel

theorem parity_integral : (List.range 19).all (fun i =>
    (List.range 19).all (fun j => decide (rowAt evenTail i j % 2 = 0 ∧ rowAt oddTail i j % 2 = 0))) =
      true := by decide +kernel

theorem background_charge :
    0 ≤ rowAt background 20 20 ∧
    1234*(2*((List.range 19).map (fun i => rowAt background i 20)).sum -
      rowAt background 20 20) + 10000*rowAt background 20 20 ≤ 1234 * (-808473530) :=
  by decide +kernel

noncomputable section

def evalF (p : ℝ) (A : Set Torus) (k : Key) := F p A k.1

theorem value_negate (f : Key → ℝ) (l : List Item) :
    value f (l.map negate) = -value f l := by
  induction l with
  | nil => simp [value]
  | cons q qs ih =>
    rw [List.map_cons,value,value,ih,negate]
    simp only [Int.cast_neg]; ring

variable {A : Set Torus} {p : ℝ}

theorem exact_equation (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) :
    value (evalF p A) equation = 0 := by
  have hn : ∀ k, 0 ≤ evalF p A k := fun k => F_nonneg hA hd p _
  have hh := settle_sound hn credit
  rw [value_negate] at hh
  exact le_antisymm (settle_sound hn debit) (neg_nonpos.mp hh)

theorem at_zero (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) : F p A 0 = 1 := by
  simpa only [F,radial,Nat.cast_zero,zero_div,mul_zero,Real.sinc_zero,mul_one] using
    (weight_sum hA hd).tsum_eq

theorem at_unit (hA : MeasurableSet A) (hd : 0 < density A) (hg : HasGap p A) :
    F p A 1000 = 0 := by
  unfold F radial
  norm_num
  exact (sinc_moment hA hd hg).tsum_eq

theorem getScalar_value (p : ℝ) (A : Set Torus) {l : List Term} (h : l.all isScalar) :
    value (evalF p A) (l.map getScalar) = addUp (momentOf p A) l := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, value, ih h.2,addUp]
    rcases q with ⟨a,c⟩
    cases a with
    | scalar d => rw [scalar_moment]; rfl
    | _ => simp [isScalar] at h

theorem upper_value (p : ℝ) (A : Set Torus) (us : List Upper) :
    value (evalF p A) (us.map upperLine) = (us.map (upperScalar (F p A))).sum := by
  induction us with
  | nil => simp [value]
  | cons u us ih =>
    simp only [List.map_cons,value,upperLine,D,evalF,Int.cast_natCast,List.sum_cons,upperScalar] at *
    rw [ih]

theorem cut_value (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (cs : List Cut) :
    value (evalF p A) (cs.flatMap cutLine) = (cs.map (cutScalar (F p A))).sum := by
  induction cs with
  | nil => simp [value]
  | cons c cs ih =>
    rw [List.flatMap_cons, value_append,ih,List.map_cons,List.sum_cons]
    cases he : c.outside <;> simp [cutLine,cutScalar,he,D,value,evalF,at_zero hA hd]; ring

end
end Track175.ScalarBook
