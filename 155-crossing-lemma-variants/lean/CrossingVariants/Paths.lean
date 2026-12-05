import CrossingVariants.RatTools

namespace CrossingVariants

/-- Count unordered pairs of different positions in an incidence list. -/
def wedge : Nat → Nat
  | 0 => 0
  | k+1 => wedge k+k

theorem wedge_twice (k : Nat) : 2*(wedge k : Q)+(k : Q) = (k : Q)^2 := by
  induction k with
  | zero => decide +kernel
  | succ k ih => simp only [wedge,Rat.natCast_add]; grind

def blocks (ds : List Nat) (D : Nat) : Q := total ds (fun h => ((h/D : Nat) : Q))
def residual (D h : Nat) : Q := ((h%D : Nat) : Q)
def pathCount (ds : List Nat) (D : Nat) :=
  total ds fun h => ((h/D : Nat) : Q)*(wedge D : Q)+(wedge (h%D) : Q)

theorem split_degrees (ds : List Nat) (D : Nat) :
    total ds (fun h => (h : Q)) = blocks ds D*D+total ds (residual D) := by
  induction ds with
  | nil => simp [blocks]; grind
  | cons h ds ih =>
    have H := Nat.mod_add_div h D
    have H' : (residual D h)+(D : Q)*((h/D : Nat) : Q) = (h : Q) := by unfold residual; exact_mod_cast H
    change (h : Q)+total ds (fun j => (j : Q)) = (((h/D : Nat) : Q)+blocks ds D)*D+
      (residual D h+total ds (residual D))
    rw [ih]; grind

theorem split_paths (ds : List Nat) (D : Nat) :
    2*pathCount ds D+total ds (fun h => (h : Q)) =
    blocks ds D*(D : Q)^2+total ds (fun h => (residual D h)^2) := by
  induction ds with
  | nil => simp [blocks,pathCount]
  | cons h ds ih =>
    have H := wedge_twice D; have R := wedge_twice (h%D)
    have H' : residual D h+(D : Q)*((h/D : Nat) : Q) = h := by unfold residual; exact_mod_cast Nat.mod_add_div h D
    change 2*((((h/D : Nat) : Q)*(wedge D : Q)+(wedge (h%D) : Q))+pathCount ds D)+
      ((h : Q)+total ds (fun j => (j : Q))) =
      (((h/D : Nat) : Q)+blocks ds D)*((D : Q)^2)+((residual D h)^2+total ds (fun j => (residual D j)^2))
    change 2*(wedge (h%D) : Q)+residual D h=(residual D h)^2 at R
    have HG := congrArg (fun z : Q => ((h/D : Nat) : Q)*z) H
    grind

/-- Sum of squared deviations gives finite Cauchy–Schwarz. -/
theorem sum_squares (ds : List α) (f : α → Q) (mean : Q)
    (h : total ds f = mean*ds.length) : mean^2*ds.length ≤ total ds (fun i => (f i)^2) := by
  have H := total_nonneg ds (f := fun i => (f i-mean)^2) (fun i _ => by
    by_cases h : 0 ≤ f i-mean
    · exact Rat.pow_nonneg h
    · have h' := Rat.mul_nonneg (a := -(f i-mean)) (b := -(f i-mean)) (by grind) (by grind); grind)
  have ex (ls : List α) : total ls (fun i => (f i-mean)^2) =
      total ls (fun i => (f i)^2)-2*mean*total ls f+mean^2*ls.length := by
    induction ls with
    | nil => simp; grind
    | cons i ls ih => simp only [total_cons,List.length_cons]; rw [ih]; grind
  rw [ex,h] at H; grind

theorem split_path_cauchy (ds : List Nat) (D : Nat) {n m d c : Q}
    (order : (ds.length : Q) = n) (degree : total ds (fun h => (h : Q)) = 2*m)
    (density : m = d*n) (centers : blocks ds D = c*n) :
    n*(c*(D : Q)^2+(2*d-c*D)^2) ≤ 2*(pathCount ds D+m) := by
  have s := split_degrees ds D
  rw [degree,centers,density] at s
  have sq := sum_squares ds (residual D) (2*d-c*D) (by rw [order]; grind)
  rw [order] at sq
  have W := split_paths ds D
  rw [degree,centers] at W; grind

theorem path_quadratic (c : Q) :
    (13/4 : Q)*(1+2*c/3) < 4-3*c+9*c^2 := by
  have sq : 0 ≤ (108*c-31)^2 := by
    by_cases h : 0 ≤ 108*c-31
    · exact Rat.pow_nonneg h
    · have := Rat.mul_nonneg (a := -(108*c-31)) (b := -(108*c-31)) (by grind) (by grind); grind
  grind

theorem path_cube {c : Q} (hc : 0 ≤ c) : (1+c)^2 ≤ (1+2*c/3)^3 := by
  have h₂ := Rat.pow_nonneg (n := 2) hc; have h₃ := Rat.pow_nonneg (n := 3) hc; grind

theorem split_delta {c D d : Q} (hc : 0 ≤ c) (hd : 0 ≤ d) (delta : 3*d ≤ D) :
    d^2*(4-3*c+9*c^2) ≤ c*D^2+(2*d-c*D)^2 := by
  have v := Rat.mul_nonneg (show 0 ≤ D-3*d by grind) (show 0 ≤ D-d by grind)
  have w := Rat.mul_nonneg (show 0 ≤ D-3*d by grind) (show 0 ≤ D+3*d by grind)
  have h := Rat.mul_nonneg hc v
  have hh := Rat.mul_nonneg (Rat.mul_nonneg hc hc) w
  grind

end CrossingVariants
