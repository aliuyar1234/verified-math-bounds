import CrossingVariants.RatTools

namespace CrossingVariants

/-- Subsets of an ordered n-element set, one independent bit per element. -/
def Mask : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Mask n

def mix (p x y : Q) : Q := (1-p)*x+p*y

def expect (p : Q) : (n : Nat) → (Mask n → Q) → Q
  | 0, f => f ()
  | n+1, f => mix p (expect p n fun s => f (false,s)) (expect p n fun s => f (true,s))

theorem mix_mono {p x y u v : Q} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : x ≤ u) (hy : y ≤ v) :
    mix p x y ≤ mix p u v := by
  have := Rat.mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-p by grind)
  have := Rat.mul_le_mul_of_nonneg_left hy hp
  unfold mix; grind

theorem expect_mono {p : Q} (hp : 0 ≤ p) (hp' : p ≤ 1) (n) {f g : Mask n → Q}
    (h : ∀ s, f s ≤ g s) : expect p n f ≤ expect p n g := by
  induction n with
  | zero => exact h ()
  | succ n ih => exact mix_mono hp hp' (ih fun s => h (false,s)) (ih fun s => h (true,s))

theorem expect_const (p c : Q) (n : Nat) : expect p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [expect,ih,mix]; grind

theorem expect_linear (p a b : Q) (n) (f g : Mask n → Q) :
    expect p n (fun s => a*f s + b*g s) = a*expect p n f + b*expect p n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [expect]; rw [ih,ih]; unfold mix; grind

theorem expect_total (p : Q) (n) (xs : List α) (f : α → Mask n → Q) :
    expect p n (fun s => total xs (fun x => f x s)) = total xs (fun x => expect p n (f x)) := by
  induction xs with
  | nil => exact expect_const p 0 n
  | cons x xs ih =>
    simp only [total_cons]
    have h := expect_linear p 1 1 n (f x) (fun s => total xs fun i => f i s)
    simpa [Rat.one_mul, ih] using h

def size : (n : Nat) → Mask n → Nat
  | 0, _ => 0
  | n+1, (v,s) => size n s + (if v then 1 else 0)

def survives : (n : Nat) → Mask n → Mask n → Bool
  | 0, _, _ => true
  | n+1, (w,ws), (v,vs) => (!w || v) && survives n ws vs

def oneIf (b : Bool) : Q := if b then 1 else 0

theorem cylinder_probability (p : Q) (n) (w : Mask n) :
    expect p n (fun s => oneIf (survives n w s)) = p^(size n w) := by
  induction n with
  | zero => simp [expect, survives, oneIf, size]
  | succ n ih =>
    obtain ⟨v,ws⟩ := w
    cases v <;> simp [size, survives, expect, mix, Rat.pow_succ, oneIf, expect_const] <;> grind [oneIf]

def observed (ws : List (Mask n)) (s : Mask n) : Q :=
  total ws fun w => oneIf (survives n w s)

theorem expected_observed (p : Q) (ws : List (Mask n)) :
    expect p n (observed ws) = total ws (fun w => p^(size n w)) := by
  unfold observed; rw [expect_total]; simp only [cylinder_probability]

theorem expected_uniform (p : Q) (ws : List (Mask n)) (k : Nat)
    (h : ∀ w ∈ ws, size n w = k) : expect p n (observed ws) = ws.length * p^k := by
  rw [expected_observed, total_congr ws (g := fun _ => p^k) (by intro w hw; rw [h w hw]), total_const]

theorem pow_antitone {p : Q} (hp : 0 ≤ p) (hp' : p ≤ 1) {i j : Nat} (h : i ≤ j) :
    p^j ≤ p^i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Rat.le_refl
  | succ d ih =>
    rw [Nat.add_succ, Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_left hp' (Rat.pow_nonneg (n := i+d) hp); grind

theorem expected_bounded_below {p : Q} (hp : 0 ≤ p) (hp' : p ≤ 1) (ws : List (Mask n))
    (k : Nat) (h : ∀ w ∈ ws, size n w ≤ k) :
    ws.length * p^k ≤ expect p n (observed ws) := by
  rw [expected_observed, ← total_const]
  exact total_mono ws fun w hw => pow_antitone hp hp' (h w hw)

end CrossingVariants
