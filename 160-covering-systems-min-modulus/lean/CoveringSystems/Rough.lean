import CoveringSystems.Early

namespace CoveringSystems.Rough

abbrev cutoff : Nat := 13225
abbrev δScale : Nat := 10000

def den (p : Nat) : Nat := (p-1)*p^2

/-- The numerators of the geometric tails starting at exponents one, two, or three. -/
def column (p d : Nat) : Nat :=
  if cutoff ≤ d*p then p^2 else if cutoff ≤ d*p^2 then p else 1

def load (p : Nat) (ds : List Nat) : Nat := (ds.map (column p)).sum

def count (ds : List Nat) (m : Nat) : Nat := ds.countP (fun d => decide (d*m < cutoff))

def excluded (p : Nat) (ds : List Nat) : Nat := (p-1)*(p*count ds p + count ds (p^2))

private theorem column_split {p d : Nat} (hp : 1 ≤ p) :
    column p d + (p-1)*(p*(if d*p < cutoff then 1 else 0) + (if d*p^2 < cutoff then 1 else 0)) = p^2 := by
  have hmon : d*p ≤ d*p^2 := Nat.mul_le_mul_left d (by
    have := Nat.mul_le_mul_right p hp
    simpa [Nat.pow_two] using this)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp
  have h2 : p^2 = (p-1)*p+p := by rw [hk]; simp; grind
  by_cases h1 : cutoff ≤ d*p <;> by_cases he : cutoff ≤ d*p^2 <;>
    simp [column, *] <;> grind

theorem load_add_excluded {p : Nat} (hp : 1 ≤ p) (ds : List Nat) :
    load p ds + excluded p ds = ds.length*p^2 := by
  induction ds with
  | nil => simp [load, excluded, count]
  | cons d ds ih =>
    have he := column_split (p := p) (d := d) hp
    simp only [load, List.map_cons, List.sum_cons, excluded, count, List.countP_cons,
      List.length_cons, decide_eq_true_eq] at ih ⊢
    grind only

/-- Every later column from the second power of a rough virtual prime is unrestricted. -/
theorem high_column {p d r v : Nat} (hp : 29 ≤ p) (hr : 29 ≤ r) (hd : 1 ≤ d) (hv : 2 ≤ v) :
    column p (d*r^v) = p^2 := by
  have ha := Nat.pow_le_pow_right (by omega : 0 < r) hv
  have hb := Nat.pow_le_pow_left hr 2
  have h := Nat.mul_le_mul (Nat.mul_le_mul hd (Nat.le_trans hb ha)) hp
  have hlarge : cutoff ≤ d*r^v*p := by change 1*29^2*29 ≤ d*r^v*p at h; unfold cutoff; omega
  simp [column, hlarge]

private theorem low_column {p d r : Nat} (hp : 29 ≤ p) (hr : 29 ≤ r) (hd : 1 ≤ d) :
    column p (d*r) + (p-1)*p*(if d*(r*p) < cutoff then 1 else 0) = p^2 := by
  have hh := Nat.mul_le_mul (Nat.mul_le_mul hd hr) (Nat.pow_le_pow_left hp 2)
  have h' : ¬d*r*p^2 < cutoff := by change 1*29*29^2 ≤ d*r*p^2 at hh; unfold cutoff; omega
  have h := column_split (p := p) (d := d*r) (by omega)
  simp only [ite_eq_right h', Nat.add_zero] at h
  simpa [Nat.mul_assoc] using h

def mixed (p r : Nat) (ds : List Nat) : Nat := (p-1)*p*count ds (r*p)

theorem low_load {p r : Nat} (hp : 29 ≤ p) (hr : 29 ≤ r) (ds : List Nat) (hd : ∀ d ∈ ds, 0 < d) :
    load p (ds.map (· * r)) + mixed p r ds = ds.length*p^2 := by
  induction ds with
  | nil => simp [load, mixed, count]
  | cons d ds ih =>
    have ht := ih (fun x hx => hd x (by simp [hx]))
    have he := low_column hp hr (hd d (by simp))
    simp only [load, List.map_cons, List.sum_cons, mixed, count, List.countP_cons,
      List.length_cons, decide_eq_true_eq] at ht ⊢
    grind only

theorem high_load {p r v : Nat} (hp : 29 ≤ p) (hr : 29 ≤ r) (hv : 2 ≤ v)
    (ds : List Nat) (hd : ∀ d ∈ ds, 0 < d) : load p (ds.map (· * r^v)) = ds.length*p^2 := by
  induction ds with
  | nil => simp [load]
  | cons d ds ih =>
    have he := high_column hp hr (hd d (by simp)) hv
    have ht := ih (fun x hx => hd x (by simp [hx]))
    simp only [load, List.map_cons, List.sum_cons, List.length_cons] at ht ⊢
    rw [he, ht, Nat.add_mul]; omega

def hinge (p a z : Nat) : Nat := δScale*z - a*den p

theorem hinge_increment (p a x y : Nat) :
    hinge p a (x+y) - hinge p a x = min (δScale*y) (hinge p a (x+y)) := by
  simp only [hinge, Nat.mul_add]; omega

/-- Number of residue slots claimed by the admissible powers through a finite depth,
counting overlaps with multiplicity. -/
def slots (p d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => p * slots p d n + (if cutoff ≤ d*p^(n+1) then 1 else 0)

private theorem eligible {p d n : Nat} (hp : 29 ≤ p) (hd : 0 < d) (hn : 3 ≤ n) : cutoff ≤ d*p^n := by
  have h := Nat.mul_le_mul (show 1 ≤ d from hd) (Nat.le_trans (Nat.pow_le_pow_left hp 3)
    (Nat.pow_le_pow_right (by omega : 0 < p) hn))
  unfold cutoff; omega

/-- The nonzero tail term makes the geometric upper bound exact at every depth from three on. -/
theorem slots_exact {p d n : Nat} (hp : 29 ≤ p) (hd : 0 < d) (hn : 3 ≤ n) :
    den p * slots p d n + p^2 = column p d * p^n := by
  have hp1 : (p-1)+1 = p := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    have h3 := eligible (p := p) (d := d) (n := 3) hp hd (by decide)
    have hmon : d*p ≤ d*p^2 := Nat.mul_le_mul_left d (by
      have := Nat.mul_le_mul_right p (show 1 ≤ p by omega)
      simpa [Nat.pow_two] using this)
    change den p * slots p d 3 + p^2 = column p d * p^3
    simp only [slots, ite_eq_left h3, Nat.pow_one, Nat.mul_zero, Nat.zero_add, column, den]
    by_cases h : cutoff ≤ d*p <;> by_cases hh : cutoff ≤ d*p^2 <;>
      simp only [ite_eq_left, *, Nat.mul_one] <;> grind only
  | succ k ih =>
    have he := eligible (p := p) (d := d) (n := 3+k+1) hp hd (by omega)
    change den p * (p * slots p d (3+k) + (if cutoff ≤ d*p^(3+k+1) then 1 else 0)) + p^2 = _
    rw [ite_eq_left he, Nat.pow_succ]
    have hm := congrArg (· * p) (ih (by omega))
    unfold den at *
    grind only

/-- The excluded-divisor credit, clipped when the unrestricted scalar charge is small. -/
def clipped (p a : Nat) (ds : List Nat) : Nat :=
  min (δScale * excluded p ds) (hinge p a (ds.length*p^2))

theorem clipped_exact {p : Nat} (hp : 1 ≤ p) (a : Nat) (ds : List Nat) :
    hinge p a (ds.length*p^2) - hinge p a (load p ds) = clipped p a ds := by
  unfold clipped
  rw [← load_add_excluded hp ds, hinge_increment]

/-- Lower credit from the retained aligned atoms after prime 29. -/
def credit31 (limit : Nat) : Nat := Id.run do
  let prior := Early.schedule ++ [(29,211)]
  let mut total := 0
  for x in Early.atoms prior limit do
    total := total + x.pointWeight * clipped 31 388 x.divisors
  return total * 2^54 / ((prior.map Early.scale).prod * den 31 * (10000-388))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem credit31_5000 : credit31 5000 = 2303638709596152 := by decide +kernel

end CoveringSystems.Rough
