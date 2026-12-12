module

public import Track175.Elimination

@[expose] public section

noncomputable section
namespace Track175.Elimination

abbrev Vector := ℕ → ℝ
def drop (x : Vector) : Vector := fun i => x (i+1)

def dot : List ℤ → Vector → ℝ
  | [], _ => 0
  | a::v, x => a*x 0 + dot v (drop x)

def quad : Rows → Vector → ℝ
  | [], _ => 0
  | []::rs, x => quad rs (drop x)
  | (a::v)::rs, x => a*x 0^2 + 2*x 0*dot v (drop x) + quad rs (drop x)

def PSD (A : Rows) := ∀ x : Vector, 0 ≤ quad A x

theorem exact_eq {d z w : ℤ} (h : divExact d z = some w) : (d : ℝ)*w = z := by
  unfold divExact at h
  split at h
  · rename_i he
    cases h
    exact_mod_cast (show d*(z/d) = z by linarith [Int.emod_add_mul_ediv z d])
  · contradiction

theorem row_eq {d a b : ℤ} {v r w : List ℤ} (h : row d a b v r = some w) (x : Vector) :
    (d : ℝ)*dot w x = (a : ℝ)*dot r x - (b : ℝ)*dot v x := by
  induction v generalizing r w x with
  | nil =>
    cases r with
    | nil => simp [row] at h; simp [h, dot]
    | cons => simp [row] at h
  | cons u v ih =>
    cases r with
    | nil => simp [row] at h
    | cons t ts =>
      cases he : divExact d (a*t-b*u) with
      | none => simp [row, he] at h
      | some c =>
        cases hs : row d a b v ts with
        | none => simp [row, he, hs] at h
        | some cs =>
          simp [row, he, hs] at h
          subst w
          have hm := exact_eq he
          push_cast at hm
          rw [dot, dot, dot]
          linarith [ih hs (drop x), congrArg (fun y : ℝ => y*x 0) hm]

theorem reduce_eq {d a : ℤ} {u : List ℤ} {rs zs : Rows} (h : reduce d a u rs = some zs)
    (x : Vector) : (d : ℝ)*quad zs x = (a : ℝ)*quad rs x - dot u x^2 := by
  induction u generalizing rs zs x with
  | nil =>
    cases rs with
    | nil => simp [reduce] at h; simp [h, quad, dot]
    | cons => simp [reduce] at h
  | cons b bs ih =>
    cases rs with
    | nil => simp [reduce] at h
    | cons r rs =>
      cases r with
      | nil => simp [reduce, row] at h
      | cons c cs =>
        cases hd : divExact d (a*c-b*b) with
        | none => simp [reduce, row, hd] at h
        | some t =>
          cases hr : row d a b bs cs with
          | none => simp [reduce, row, hd, hr] at h
          | some ts =>
            cases hs : reduce d a bs rs with
            | none => simp [reduce, row, hd, hr, hs] at h
            | some ws =>
              simp [reduce, row, hd, hr, hs] at h
              subst zs
              have hm := exact_eq hd
              push_cast at hm
              rw [quad, quad, dot]
              linarith only [ih hs (drop x), congrArg (fun y : ℝ => y*x 0^2) hm,
                congrArg (fun y : ℝ => 2*x 0*y) (row_eq hr (drop x))]

theorem schur {d a : ℤ} {u : List ℤ} {rs zs : Rows} (hd : 0 < d) (ha : 0 < a)
    (h : reduce d a u rs = some zs) (hp : PSD zs) : PSD ((a::u)::rs) := by
  intro x
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply nonneg_of_mul_nonneg_right _ ha'
  rw [quad]
  linarith only [sq_nonneg ((a : ℝ)*x 0 + dot u (drop x)), reduce_eq h (drop x),
    mul_nonneg hd'.le (hp (drop x))]

theorem check_correct {n : ℕ} {d : ℤ} {A : Rows} (hd : 0 < d) (h : check n d A = true) :
    PSD A := by
  induction n generalizing A d with
  | zero =>
    cases A with
    | nil => intro x; simp [quad]
    | cons => simp [check] at h
  | succ n ih =>
    cases A with
    | nil => simp [check] at h
    | cons r rs =>
      cases r with
      | nil => simp [check] at h
      | cons a u =>
        rw [check] at h
        split at h
        · rename_i ha
          cases he : reduce d a u rs with
          | none => simp [he] at h
          | some zs =>
            rw [he] at h
            exact schur hd ha he (ih ha h)
        · contradiction

end Track175.Elimination
