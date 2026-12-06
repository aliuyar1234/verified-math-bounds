import CoveringSystems.Nesting

namespace CoveringSystems.Exponent

/-- The uniform positive exponent, cut off by folding the entire tail into the last exponent. -/
def positiveLaw (u : Rat) : Nat → List (Nat × Rat)
  | 0 => [(1,1)]
  | n+1 => (1,1-u) :: (positiveLaw u n).map (fun (v,w) => (v+1,u*w))

theorem mass_map_scale (xs : List (α × Rat)) (f : α → β) (g : β → Rat) (s : Rat) :
    mass (xs.map (fun (x,w) => (f x,s*w))) g = s*mass xs (fun x => g (f x)) := by
  induction xs with
  | nil => simp [mass]
  | cons z zs ih => simp only [List.map_cons, mass, ih]; grind only

private theorem scaled_positive (xs : List (α × Rat)) (hp : Positive xs) (f : α → β) {s : Rat} (hs : 0 ≤ s) :
    Positive (xs.map (fun (x,w) => (f x,s*w))) := by
  intro z hz; obtain ⟨x,h,rfl⟩ := List.mem_map.mp hz
  exact Rat.mul_nonneg hs (hp x h)

theorem positiveLaw_positive {u : Rat} (hu : 0 ≤ u) (hu' : u ≤ 1) (n : Nat) : Positive (positiveLaw u n) := by
  induction n with
  | zero => intro z h; simp [positiveLaw] at h; subst z; decide
  | succ n ih =>
    intro z h; rcases List.mem_cons.mp h with rfl | hz
    · change 0 ≤ 1-u; grind
    · exact scaled_positive _ ih (·+1) hu z hz

theorem positiveLaw_total (u : Rat) (n : Nat) : mass (positiveLaw u n) (fun _ => 1) = 1 := by
  induction n with
  | zero => change (1:Rat)*1 + 0 = 1; grind
  | succ n ih => rw [positiveLaw, mass, mass_map_scale _ (·+1) _ u, ih]; grind only

private theorem all_positive (u : Rat) (n : Nat) : ∀ z ∈ positiveLaw u n, 0 < z.1 := by
  cases n with
  | zero => intro z h; simp [positiveLaw] at h; subst z; decide
  | succ n =>
    intro z hz; rcases List.mem_cons.mp hz with rfl | h
    · exact Nat.zero_lt_one
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h; exact Nat.succ_pos _

theorem mass_congr_on (xs : List (α × Rat)) {f g : α → Rat} (h : ∀ z ∈ xs, f z.1 = g z.1) :
    mass xs f = mass xs g := by
  induction xs with
  | nil => rfl
  | cons z zs ih => simp only [mass, h z (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem positiveLaw_tail (u : Rat) {e n : Nat} (he : e ≤ n) :
    mass (positiveLaw u n) (fun t => flag (decide (e+1 ≤ t))) = u^e := by
  induction e generalizing n with
  | zero =>
    rw [mass_congr_on _ (g := fun _ => 1) (fun z hz => by
      have := all_positive u n z hz; simp [flag]; omega), positiveLaw_total]
    simp
  | succ e ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [positiveLaw, mass, mass_map_scale _ (·+1) _ u]
      simp only [Nat.succ_le_succ_iff, flag]
      have ht := ih (n := n) (by omega)
      simp only [flag] at ht
      rw [ht, Rat.pow_succ]; grind only

/-- The finite capped exponent law at a stage of depth `n+1`. -/
def law (u ρ : Rat) (n : Nat) : List (Nat × Rat) :=
  (0,1-ρ*u) :: (positiveLaw u n).map (fun (v,w) => (v,ρ*u*w))

theorem law_mean (u ρ : Rat) (n : Nat) (f : Nat → Rat) :
    mass (law u ρ n) f = (1-ρ*u)*f 0 + ρ*u*mass (positiveLaw u n) f := by
  rw [law, mass, mass_map_scale _ (fun x => x) _ (ρ*u)]

theorem law_total (u ρ : Rat) (n : Nat) : mass (law u ρ n) (fun _ => 1) = 1 := by
  rw [law_mean, positiveLaw_total]; grind only

theorem law_tail (u ρ : Rat) {n e : Nat} (he : e ≤ n) :
    mass (law u ρ n) (fun t => flag (decide (e+1 ≤ t))) = ρ*u^(e+1) := by
  rw [law_mean, positiveLaw_tail u he, Rat.pow_succ]
  simp [flag]; grind only

end CoveringSystems.Exponent
