import CoveringSystems.LowerEvolution

namespace CoveringSystems.HeightAtoms
open DivisorModel PrimeStage FixedLaw

/-- Probability of the given divisor count after the indicated primes. -/
def probability (pre : List PrimeStage) (h : Nat) :=
  expectation pre (fun ds => flag (decide (ds.length=h))) [1]

def multiplied (pre : List PrimeStage) (h d : Nat) :=
  expectation pre (fun ds => flag (decide (ds.length*d=h))) [1]

theorem multiplied_eq (pre : List PrimeStage) {h d v : Nat} (hd : 0<d) (hv : v*d=h) :
    multiplied pre h d=probability pre v := by
  have B (xs : List Nat) : (xs.length*d=h) ↔ xs.length=v := by
    rw [← hv]; exact ⟨fun e => Nat.eq_of_mul_eq_mul_right hd e,fun e => congrArg (·*d) e⟩
  simp only [multiplied,probability,B]

theorem multiplied_nonneg (pre : List PrimeStage) (h d : Nat) : 0≤multiplied pre h d := by
  have H := expectation_ordered pre (ds:=[1]) (by simp) (f:=fun _ => 0)
    (g:=fun ds => flag (decide (ds.length*d=h))) (fun _ _ => by unfold flag; split <;> decide)
  rwa [expectation_constant] at H

theorem atom_step (pre : List PrimeStage) (b : PrimeStage) (h : Nat) :
    probability (pre++[b]) h=mass (Exponent.law b.u (Fibre.cap b.δ) b.depth)
      (fun e => multiplied pre h (e+1)) := by
  unfold probability multiplied; rw [expectation_concat]
  let m := Exponent.law b.u (Fibre.cap b.δ) b.depth
  let f (e : Nat) (ds : List Nat) := flag (decide (ds.length*(e+1)=h))
  have eq (xs : List Nat) :
      expectation [b] (fun ds => flag (decide (ds.length=h))) xs = mass m (fun e => f e xs) := by
    rw [expectation_step]; apply mass_congr
    intro e; change flag (decide ((extend b.prime xs e).length=h))=_
    rw [length_extend]
  rw [funext eq]
  have F (xs : List (Nat × Rat)) (ds : List Nat) :
      expectation pre (fun a => mass xs (fun e => f e a)) ds=mass xs (fun e => expectation pre (f e) ds) := by
    induction xs with
    | nil => exact expectation_constant ..
    | cons z zs ih =>
      simp only [mass]; rw [expectation_add,ih]
      suffices hh : expectation pre (fun a => z.2*f z.1 a) ds=z.2*expectation pre (f z.1) ds by rw [hh]
      simp only [Rat.mul_comm z.2,expectation_scale]
  exact F m [1]

/-- Row entries are dyadic lower bounds on height times probability. The parent
lookup can omit any factors for which no lower bound has been retained. -/
def Valid (pre : List PrimeStage) (heights cells : Nat → Nat) (size : Nat) :=
  ∀ i, i<size → (cells i : Rat) ≤ (FixedLaw.scale : Rat)*(heights i : Rat)*probability pre (heights i)

def source (cells : Nat → Nat) (parent : Nat → Option Nat) (e : Nat) :=
  match parent e with
  | none => 0
  | some i => (e+1)*cells i

def rowSum (p a k : Nat) (f : Nat → Nat) :=
  ((List.range k).map (fun e => FixedLaw.probability p a e*f e)).sum

theorem cell_sound {pre : List PrimeStage} {heights cells : Nat → Nat} {size : Nat}
    (valid : Valid pre heights cells size) (b : PrimeStage) {a k h m : Nat}
    (ha : a≤5000) (hs : b.δ=(a : Rat)/10000) (hk : k≤b.depth+1)
    (parent : Nat → Option Nat)
    (aligned : ∀ e i, e<k → parent e=some i → i<size ∧ heights i*(e+1)=h)
    (check : m*FixedLaw.scale ≤ rowSum b.prime a k (source cells parent)) :
    (m : Rat) ≤ (FixedLaw.scale : Rat)*(h : Rat)*probability (pre++[b]) h := by
  have h (e : Nat) : 0 ≤ multiplied pre h (e+1)*((FixedLaw.scale : Rat)*(h : Rat)) :=
    Rat.mul_nonneg (multiplied_nonneg ..) (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
  have old := FixedLaw.lower_sound b ha hs hk (source cells parent) _ h (by
    intro e he
    cases index : parent e with
    | none => simpa [source,index] using h e
    | some i =>
      obtain ⟨hi,eq⟩ := aligned e i he index
      have raw := Rat.mul_le_mul_of_nonneg_left (valid i hi) (Rat.natCast_nonneg (a:=e+1))
      have fact := congrArg (fun z : Nat => (z : Rat)) eq
      rw [Rat.natCast_mul] at fact
      simp only [source,index,Rat.natCast_mul,multiplied_eq pre (Nat.succ_pos _) eq]
      rw [← fact]; grind only)
  rw [mass_mul_right,← atom_step] at old
  have le : m ≤ FixedLaw.lower b.prime a k (source cells parent) := Nat.le_div_iff_mul_le (by decide : 0<FixedLaw.scale) |>.mpr check
  have H := Rat.natCast_le_natCast.mpr le
  exact Rat.le_trans H (by simpa only [Rat.mul_comm (probability _ _)] using old)

end CoveringSystems.HeightAtoms
