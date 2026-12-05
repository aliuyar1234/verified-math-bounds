import CrossingVariants.Probability
namespace CrossingVariants

def Decreasing (f : Nat → Q) := ∀ n, f (n+1) ≤ f n
def Convex (f : Nat → Q) := ∀ n, f (n+1)-f n ≤ f (n+2)-f (n+1)
def delta (f : Nat → Q) (n : Nat) := f (n+1)-f n

theorem delta_mono {f} (h : Convex f) {i j : Nat} (le : i ≤ j) : delta f i ≤ delta f j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  induction d with
  | zero => exact Rat.le_refl
  | succ d ih => exact Rat.le_trans (ih (by omega)) (h (i+d))

theorem extended_secant {f} (h : Convex f) (k j : Nat) :
    f k + ((j : Q)-k)*delta f k ≤ f j := by
  rcases Nat.le_total k j with hj|hj
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero => grind
    | succ d ih =>
      have := delta_mono h (show k ≤ k+d by omega); unfold delta at *; grind
  · have aux (i d : Nat) (eq : i+d = k) : f k+((i : Q)-k)*delta f k ≤ f i := by
      induction d generalizing i with
      | zero => simp_all; grind
      | succ d ih =>
        have a := ih (i+1) (by omega)
        have b := delta_mono h (show i ≤ k by omega)
        unfold delta at *; grind
    exact aux j (k-j) (by omega)

def independent : List Q → (Nat → Q) → Nat → Q
  | [], g, d => g d
  | p::ps, g, d => mix p (independent ps g d) (independent ps g (d+1))

def binomial (q : Q) (k : Nat) (g : Nat → Q) (d : Nat := 0) :=
  independent (List.replicate k q) g d

theorem binomial_succ (q : Q) (k : Nat) (g : Nat → Q) (d : Nat) :
    binomial q (k+1) g d = mix q (binomial q k g d) (binomial q k g (d+1)) := by
  simp [binomial,List.replicate_succ,independent]

theorem independent_convex {g} (h : Convex g) (ps : List Q) (prob : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    Convex (independent ps g) := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    have H := ih (by grind); obtain ⟨hl,hu⟩ := prob p (by simp)
    intro k
    have d := mix_mono hl hu (H k) (H (k+1))
    simp only [independent,mix] at *; grind

theorem independent_decreasing {g} (h : Decreasing g) (ps : List Q) (prob : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    Decreasing (independent ps g) := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    have H := ih (by grind); obtain ⟨hl,hu⟩ := prob p (by simp)
    exact fun k => mix_mono hl hu (H k) (H (k+1))

theorem sampled_convex {q : Q} (hl : 0 ≤ q) (hu : q ≤ 1) {g} (h : Convex g) (d : Nat) :
    Convex (fun k => binomial q k g d) := by
  intro k
  have H := independent_convex h (List.replicate k q) (by intro a ha; obtain rfl := List.eq_of_mem_replicate ha; exact ⟨hl,hu⟩)
  have s := Rat.mul_nonneg (Rat.mul_nonneg hl hl)
    (show 0 ≤ binomial q k g (d+2) - 2*binomial q k g (d+1) + binomial q k g d by
      have := H d; unfold binomial; grind)
  have e : binomial q (k+2) g d-2*binomial q (k+1) g d+binomial q k g d =
      q*q*(binomial q k g (d+2)-2*binomial q k g (d+1)+binomial q k g d) := by
    rw [binomial_succ,binomial_succ,binomial_succ]; unfold mix; grind
  grind only

theorem sampled_decreasing {q : Q} (hl : 0 ≤ q) (hu : q ≤ 1) {g} (h : Decreasing g) (d : Nat) :
    Decreasing (fun k => binomial q k g d) := by
  intro k
  have H := independent_decreasing h (List.replicate k q) (by intro a ha; obtain rfl := List.eq_of_mem_replicate ha; exact ⟨hl,hu⟩)
  have e := Rat.mul_le_mul_of_nonneg_left (H d) hl
  change q*binomial q k g (d+1) ≤ q*binomial q k g d at e
  change binomial q (k+1) g d ≤ _
  rw [binomial_succ]; unfold mix; grind

/-- Average over the possible positions of the distinguished edge. -/
def prefixSum (g : Nat → Q) : Nat → Q
  | 0 => g 0
  | n+1 => prefixSum g n + g (n+1)

def rankMean (g : Nat → Q) (n : Nat) := prefixSum g n / ((n : Q)+1)
def gain (a : Q) (i : Nat) := max 0 (a-(i : Q))
def priority (a : Q) := rankMean (gain a)

theorem mean_count (g : Nat → Q) (n : Nat) : rankMean g n*((n : Q)+1) = prefixSum g n := by
  have hn : (0 : Q) ≤ n := by exact_mod_cast Nat.zero_le n
  exact Rat.div_mul_cancel (by grind)

theorem mean_step (g : Nat → Q) (n : Nat) :
    ((n : Q)+2)*delta (rankMean g) n = g (n+1)-rankMean g n := by
  have h := mean_count g n; have u := mean_count g (n+1)
  simp only [prefixSum] at u; unfold delta; grind

theorem gain_decreasing (a : Q) : Decreasing (gain a) := by intro n; unfold gain; grind

theorem gain_convex (a : Q) : Convex (gain a) := by intro n; unfold gain; grind

theorem rankMean_decreasing {g} (h : Decreasing g) : Decreasing (rankMean g) := by
  have lower (n : Nat) : g n ≤ rankMean g n := by
    induction n with
    | zero => simp [rankMean,prefixSum]; grind
    | succ n ih =>
      have hn : (0 : Q) ≤ n := by exact_mod_cast Nat.zero_le n
      have hg := h n; have d := mean_step g n
      have t := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hg ih) (show 0 ≤ (n : Q)+1 by grind)
      unfold delta at d
      apply Rat.le_of_mul_le_mul_right (c := (n : Q)+2) _ (by grind)
      grind
  intro n
  have t := lower n; have u := h n; have e := mean_step g n
  have hn : (0 : Q) ≤ n := by exact_mod_cast Nat.zero_le n
  apply Rat.le_of_mul_le_mul_right (c := (n : Q)+2) _ (by grind); unfold delta at e; grind

theorem rankMean_convex {g} (h : Convex g) : Convex (rankMean g) := by
  have upper (n : Nat) : 2*delta (rankMean g) n ≤ delta g n := by
    induction n with
    | zero =>
      have := mean_step g 0; unfold delta rankMean prefixSum at *; simp at *; grind
    | succ n ih =>
      have hn : (0 : Q) ≤ n := by exact_mod_cast Nat.zero_le n
      have cg := h n
      have t := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans ih cg) (show 0 ≤ (n : Q)+1 by grind)
      have e := mean_step g n; have f := mean_step g (n+1)
      apply Rat.le_of_mul_le_mul_right (c := (n : Q)+3) _ (by grind)
      unfold delta at *; grind
  intro n
  have hn : (0 : Q) ≤ n := by exact_mod_cast Nat.zero_le n
  have d := upper n; have H := h n
  have e := mean_step g n; have f := mean_step g (n+1)
  apply Rat.le_of_mul_le_mul_right (c := (n : Q)+3) _ (by grind)
  unfold delta at *; grind

theorem priority_convex (a : Q) : Convex (priority a) := rankMean_convex (gain_convex a)
theorem priority_decreasing (a : Q) : Decreasing (priority a) := rankMean_decreasing (gain_decreasing a)
end CrossingVariants
