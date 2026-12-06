import CoveringSystems.Cylinders
import CoveringSystems.Columns
import CoveringSystems.Exponent

namespace CoveringSystems.PrimeStep

structure Constraint (ι : Type) where
  level : Nat
  residue : Int
  weight : ι → Rat
  weightNonneg : Nonneg weight

private def mkColumn (u ρ : Rat) (hit : Constraint ι → Nat → Bool) (c : Constraint ι) : Cylinder Nat ι :=
  ⟨hit c, c.weight, c.weightNonneg, ρ*u^(c.level+1)⟩

def onResidues (p : Nat) (c : Constraint ι) (t : Nat) : Bool :=
  decide (ResidueStage.Hits (p^(c.level+1),c.residue) t)

def onLevels (c : Constraint ι) (t : Nat) : Bool := decide (c.level+1 ≤ t)

private theorem nested_same (F : (ι → Rat) → Rat) (cs : List (Constraint ι)) (u ρ : Rat)
    (f g : Constraint ι → Nat → Bool) (x : ι → Rat) :
    nested F (cs.map (mkColumn u ρ f)) x = nested F (cs.map (mkColumn u ρ g)) x := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, nested, mkColumn]; rw [ih]

private def tiltedLaw (b : SieveStep Nat) (s : Nat) := (b.fibre s).map (fun z => (z.1,z.2*b.tilt s z.1))

private theorem tilted_mean (b : SieveStep Nat) (s : Nat) (f : Nat → Rat) :
    mass (tiltedLaw b s) f = b.average s f := by
  unfold tiltedLaw SieveStep.average
  generalize b.fibre s = xs
  induction xs with
  | nil => rfl
  | cons z zs ih => simp only [List.map_cons, mass, ih]; grind only

private theorem tilted_positive (b : SieveStep Nat) (s : Nat) : Positive (tiltedLaw b s) := by
  intro z hz; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  exact Rat.mul_nonneg (b.positive s q hq) (b.tilt_nonneg s q.1)

private theorem const_mean (μ : List (Nat × Rat)) (h : mass μ (fun _ => 1)=1) (c : Rat) :
    mass μ (fun _ => c) = c := by have hh := mass_mul_right μ (fun _ => 1) c; simpa [h] using hh

private theorem at_zero (u ρ : Rat) (cs : List (Constraint ι)) (x : ι → Rat) :
    actual (cs.map (mkColumn u ρ onLevels)) x 0 = x := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simpa [actual, mkColumn, onLevels] using ih

/-- The state vector retained after applying either the true residue conditions or the aligned thresholds. -/
def state (cs : List (Constraint ι)) (hit : Constraint ι → Nat → Bool) (x : ι → Rat) (t : Nat) : ι → Rat :=
  actual (cs.map (mkColumn 0 0 hit)) x t

private theorem state_eq (u ρ : Rat) (cs : List (Constraint ι)) (hit : Constraint ι → Nat → Bool)
    (x : ι → Rat) (t : Nat) : actual (cs.map (mkColumn u ρ hit)) x t = state cs hit x t := by
  unfold state
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, actual, mkColumn, ih]

theorem power_inv_cancel {p : Nat} (hp : 0 < p) (e : Nat) :
    ((p^e : Nat) : Rat)*(p : Rat)⁻¹^e = 1 := by
  have ht := Rat.mul_inv_cancel (p : Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr hp))
  rw [Rat.natCast_pow]
  induction e with
  | zero => simp
  | succ d ih =>
    simp only [Rat.pow_succ]
    calc
      _ = ((p : Rat)^d * (p : Rat)⁻¹^d) * ((p : Rat)*(p : Rat)⁻¹) := by grind only
      _ = _ := by rw [ih,ht]; simp

/-- The full one-prime comparison on actual arithmetic residue cylinders, allowing multiple
residues at the same depth and arbitrary nonnegative vector weights. -/
theorem residue_step {ι : Type} {F : (ι → Rat) → Rat} (hF : IncreasingDifferences F)
    (b : ResidueStage) {p n stride : Nat} (hp : 1 < p) (cop : p.Coprime stride)
    (hw : b.width=p^(n+1)) (s : Nat) (cs : List (Constraint ι))
    (depth : ∀ c ∈ cs, c.level ≤ n) (sorted : cs.Pairwise (fun i j => i.level ≤ j.level))
    (x : ι → Rat) (hx : Nonneg x) (a : Rat) (ha : (b.step stride).load s ≤ a) :
    let u : Rat := (p : Rat)⁻¹
    Fibre.charge b.δ ((b.step stride).load s) + (b.step stride).average s (fun t => F (state cs (onResidues p) x t)) ≤
      Bellman.joint b.δ a u (F x) (mass (Exponent.positiveLaw u n) (fun t => F (state cs onLevels x t))) := by
  let u := (p : Rat)⁻¹
  let ρ := Fibre.goodDensity b.δ a
  let μ := tiltedLaw (b.step stride) s
  let ν := Exponent.law u ρ n
  let A := cs.map (mkColumn u ρ (onResidues p))
  let C := cs.map (mkColumn u ρ onLevels)
  have cap_actual : ∀ c ∈ A, mass μ (fun t => flag (c.hit t)) ≤ c.cap := by
    intro d hd; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    let e := c.level+1
    have hpos : 0 < p^e := Nat.pow_pos (by omega)
    have he := Nat.pow_dvd_pow p (Nat.succ_le_succ (depth c hc))
    have h := b.cylinder_probability hpos (cop.pow_left e) (hw ▸ he) s c.residue
    have hρ := Fibre.density_mono b.δLt ha
    have hmul := Rat.le_trans h hρ
    rw [tilted_mean]
    change (b.step stride).average s (fun t => flag (onResidues p c t)) ≤ ρ*u^e
    have hh : ((p^e : Nat) : Rat)*u^e = 1 := power_inv_cancel (by omega) e
    apply Rat.le_of_mul_le_mul_left (c := ((p^e : Nat) : Rat)) _ (Rat.natCast_pos.mpr hpos)
    change ((p^e : Nat) : Rat)*(b.step stride).average s (fun t => flag (onResidues p c t)) ≤ ρ at hmul
    calc
      _ ≤ ρ := hmul
      _ = _ := by rw [show ((p^e : Nat) : Rat)*(ρ*u^e) = ρ*(((p^e : Nat) : Rat)*u^e) by grind only, hh]; simp
  have hn : ∀ t, NestedAt C t := by
    intro t; apply List.pairwise_map.mpr
    apply sorted.imp
    intro v w h
    change decide (w.level+1 ≤ t) = true → decide (v.level+1 ≤ t) = true
    simp; omega
  have href : ∀ c ∈ C, mass ν (fun t => flag (c.hit t)) = c.cap := by
    intro c hc; obtain ⟨d,h,rfl⟩ := List.mem_map.mp hc
    exact Exponent.law_tail u ρ (depth d h)
  have hm := nested_dominates hF (tilted_positive (b.step stride) s) A cap_actual x hx
  rw [nested_same F cs u ρ (onResidues p) onLevels, ← nested_value ν F C hn href] at hm
  rw [Fibre.mass_sub, Fibre.mass_sub, const_mean μ (by rw [tilted_mean, SieveStep.average_one]),
    const_mean ν (Exponent.law_total u ρ n), tilted_mean, Exponent.law_mean, at_zero] at hm
  have hA (t) : actual A x t = state cs (onResidues p) x t := state_eq ..
  have hC (t) : actual C x t = state cs onLevels x t := state_eq ..
  simp only [hA, hC] at hm
  have hδ := b.δLt
  have hncap := Fibre.cap_pos hδ
  have hcharge : Fibre.charge b.δ ((b.step stride).load s) ≤ Fibre.charge b.δ a := by
    let L := (b.step stride).load s
    change Fibre.charge b.δ L ≤ Fibre.charge b.δ a
    have hl : L ≤ a := ha
    by_cases h : a ≤ b.δ
    · simp [Fibre.charge, h, show L ≤ b.δ by grind]
    · have hp := Rat.mul_nonneg (show 0 ≤ a-b.δ by grind) (Rat.le_of_lt hncap)
      have hm := Rat.mul_le_mul_of_nonneg_right (show L-b.δ ≤ a-b.δ by grind) (Rat.le_of_lt hncap)
      simp only [Fibre.charge, ite_eq_right h]; split <;> assumption
  dsimp only
  change _ ≤ Bellman.joint b.δ a u _ _
  unfold Bellman.joint Bellman.kernel
  dsimp [ρ] at hm
  grind

end CoveringSystems.PrimeStep
