import CrossingVariants.Convex
namespace CrossingVariants

def Increasing (f : Nat → Q) := ∀ n, f n ≤ f (n+1)
def validProfile (xs : List (Q × Q)) := ∀ z ∈ xs, 0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 1

theorem independent_delta (ps : List Q) (g : Nat → Q) (d : Nat) :
    delta (independent ps g) d = independent ps (delta g) d := by
  induction ps generalizing d with
  | nil => rfl
  | cons p ps ih =>
    simp only [independent]; rw [← ih d,← ih (d+1)]; unfold delta; simp only [mix]; grind

theorem independent_increasing (ps : List Q) (pr : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) {g}
    (h : Increasing g) : Increasing (independent ps g) := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    have H := ih (by grind); have ⟨hl,hu⟩ := pr p (by simp)
    exact fun d => mix_mono hl hu (H d) (H (d+1))

theorem independent_profile_mono (xs : List (Q × Q)) (pr : validProfile xs)
    {g} (h : Increasing g) (d : Nat) :
    independent (xs.map Prod.fst) g d ≤ independent (xs.map Prod.snd) g d := by
  induction xs generalizing d with
  | nil => exact Rat.le_refl
  | cons z zs ih =>
    have ⟨hl,hm,hu⟩ := pr z (by simp)
    have pr' : validProfile zs := fun y hy => pr y (by simp [hy])
    have e := mix_mono hl (Rat.le_trans hm hu) (ih pr' d) (ih pr' (d+1))
    have mono := independent_increasing (zs.map Prod.snd) (by
      intro q hq; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
      obtain ⟨a,b,c⟩ := pr' v hv; exact ⟨Rat.le_trans a b,c⟩) h d
    have := Rat.mul_nonneg (show 0 ≤ z.2-z.1 by grind) (show 0 ≤
      independent (zs.map Prod.snd) g (d+1)-independent (zs.map Prod.snd) g d by grind)
    simp only [List.map_cons,independent,mix] at *; grind

/-- Replacing one shared Bernoulli switch by independent switches. The two
endpoint profiles may have any number of coordinates, including zero. -/
theorem split_one_vertex {p : Q} (hl : 0 ≤ p) (hu : p ≤ 1)
    (xs : List (Q × Q)) (pr : validProfile xs) {g} (h : Convex g) (d : Nat) :
    independent (xs.map fun z => mix p z.1 z.2) g d ≤
    mix p (independent (xs.map Prod.fst) g d) (independent (xs.map Prod.snd) g d) := by
  induction xs generalizing d with
  | nil => simp only [List.map_nil,independent,mix]; grind
  | cons z zs ih =>
    have ⟨a,b,c⟩ := pr z (by simp)
    have pr' : validProfile zs := fun y hy => pr y (by simp [hy])
    have ml := mix_mono hl hu a (Rat.le_trans a b)
    have mu := mix_mono hl hu (Rat.le_trans b c) c
    have ml' : 0 ≤ mix p z.1 z.2 := by unfold mix at *; grind
    have mu' : mix p z.1 z.2 ≤ 1 := by unfold mix at *; grind
    have first := mix_mono ml' mu' (ih pr' d) (ih pr' (d+1))
    have H := independent_profile_mono zs pr' (g := delta g) h d
    rw [← independent_delta,← independent_delta] at H
    have positive := Rat.mul_nonneg (Rat.mul_nonneg hl (show 0 ≤ 1-p by grind))
      (Rat.mul_nonneg (show 0 ≤ z.2-z.1 by grind) (show 0 ≤
        delta (independent (zs.map Prod.snd) g) d-delta (independent (zs.map Prod.fst) g) d by grind))
    simp only [List.map_cons,independent]
    apply Rat.le_trans first
    have eq (A B C D : Q) :
        mix p (mix z.1 A B) (mix z.2 C D) - mix (mix p z.1 z.2) (mix p A C) (mix p B D) =
          p*(1-p)*((z.2-z.1)*((D-C)-(B-A))) := by unfold mix; grind
    unfold delta at positive
    have := eq (independent (zs.map Prod.fst) g d) (independent (zs.map Prod.fst) g (d+1))
      (independent (zs.map Prod.snd) g d) (independent (zs.map Prod.snd) g (d+1))
    grind only

abbrev Feature (n : Nat) := Bool × Mask n

def featureCount (xs : List (Feature n)) (s : Mask n) :=
  xs.countP fun e => e.1 && survives n e.2 s

def probability (p : Q) (e : Feature n) : Q := if e.1 then p^(size n e.2) else 0
def dropBit (b : Bool) (e : Feature (n+1)) : Feature n := (e.1 && (!e.2.1 || b),e.2.2)

theorem drop_count (b : Bool) (s : Mask n) (xs : List (Feature (n+1))) :
    featureCount xs (b,s) = featureCount (xs.map (dropBit b)) s := by
  unfold featureCount
  rw [List.countP_map]
  apply List.countP_congr
  intro x _
  obtain ⟨a,c,tail⟩ := x
  cases a <;> cases b <;> cases c <;> simp [dropBit,survives]

theorem pow_unit {p : Q} (hl : 0 ≤ p) (hu : p ≤ 1) (k : Nat) : 0 ≤ p^k ∧ p^k ≤ 1 :=
  ⟨Rat.pow_nonneg hl, by simpa using pow_antitone hl hu (Nat.zero_le k)⟩

theorem independent_zero_one (xs : List (Feature 0)) (p : Q) (g : Nat → Q) (d : Nat) :
    independent (xs.map (probability p)) g d = g (d+featureCount xs ()) := by
  induction xs generalizing d with
  | nil => simp [featureCount,independent]
  | cons e xs ih =>
    obtain ⟨b,w⟩ := e
    cases b <;> simp [probability,size,independent,featureCount,survives,mix,ih,
      Nat.add_assoc,Nat.add_comm,Rat.add_zero] <;> grind

/-- Every shared foreign vertex is split, by induction on the actual finite
vertex set. Incidence masks may repeat and need not all have the same size. -/
theorem vertex_splitting {p : Q} (hl : 0 ≤ p) (hu : p ≤ 1) (n) (xs : List (Feature n))
    {g} (h : Convex g) (d : Nat) :
    independent (xs.map (probability p)) g d ≤ expect p n (fun s => g (d+featureCount xs s)) := by
  induction n with
  | zero => rw [independent_zero_one]; exact Rat.le_refl
  | succ n ih =>
    let pair := fun e : Feature (n+1) => (probability p (dropBit false e), probability p (dropBit true e))
    have pv (e : Feature (n+1)) : 0 ≤ (pair e).1 ∧ (pair e).1 ≤ (pair e).2 ∧ (pair e).2 ≤ 1 := by
      obtain ⟨a,b,w⟩ := e
      have := pow_unit hl hu (size n w)
      cases a <;> cases b <;> simp [pair,probability,dropBit] <;> grind
    have pm (e : Feature (n+1)) : mix p (pair e).1 (pair e).2 = probability p e := by
      obtain ⟨a,b,w⟩ := e
      cases a <;> cases b <;> simp [pair,probability,dropBit,size,mix,Rat.pow_succ] <;> grind
    have first := split_one_vertex hl hu (xs.map pair) (by
      intro z hz; obtain ⟨e,_,rfl⟩ := List.mem_map.mp hz; exact pv e) h d
    simp only [List.map_map,Function.comp_def,pm] at first
    apply Rat.le_trans first
    simp only [expect]
    apply mix_mono hl hu
    all_goals
      simp only [drop_count]
      first
      | simpa [List.map_map,Function.comp_def,pair] using ih (xs.map (dropBit false))
      | simpa [List.map_map,Function.comp_def,pair] using ih (xs.map (dropBit true))

theorem convex_partner_comparison {p : Q} (hl : 0 ≤ p) (hu : p ≤ 1) (xs : List (Mask n))
    (two : ∀ x ∈ xs, size n x = 2) {g} (h : Convex g) :
    binomial (p^2) xs.length g 0 ≤ expect p n (fun s => g (xs.countP fun e => survives n e s)) := by
  have cmp := vertex_splitting hl hu n (xs.map fun x => (true,x)) h 0
  have eq (ys : List (Mask n)) (t : ∀ x ∈ ys, size n x = 2) :
      (ys.map fun x => probability p (true,x)) = List.replicate ys.length (p^2) := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      simp only [List.map_cons,List.length_cons,List.replicate_succ]
      rw [ih (by grind)]; simp [probability,t x (by simp)]
  simpa [List.map_map,Function.comp_def,eq xs two,featureCount,List.countP_map,binomial] using cmp
end CrossingVariants
