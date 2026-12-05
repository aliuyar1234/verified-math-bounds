import FractionalChromatic.LocalGain
import FractionalChromatic.Walks
import FractionalChromatic.Monomials

namespace FractionalChromatic
open TwoHop Kernel Paths

abbrev Aux (n : Nat) := Fin n → Rat

def jump (G : SimpleGraph n) (a : Aux n) (F : Aux n → Rat) :=
  vsum (fun z => a z*(F (eraseClosed G a z)-F a))

theorem jump_linear (G : SimpleGraph n) (a : Aux n) (F H : Aux n → Rat) (u v : Rat) :
    jump G a (fun s => u*F s+v*H s) = u*jump G a F+v*jump G a H := by
  unfold jump vsum
  rw [← sumL_mul, ← sumL_mul, ← sumL_add]
  apply sumL_congr; intro _ _; grind only

theorem jump_sum (G : SimpleGraph n) (a : Aux n) (l : List α) (F : α → Aux n → Rat) :
    jump G a (fun s => sumL l (fun i => F i s)) = sumL l (fun i => jump G a (F i)) := by
  induction l with
  | nil => simp [jump, vsum, Rat.sub_self, sumL_const]
  | cons i l ih =>
    simp only [sumL_cons]
    have h := jump_linear G a (F i) (fun s => sumL l (fun j => F j s)) 1 1
    simpa only [Rat.one_mul, ih] using h

def pathP (G : SimpleGraph n) (d : Nat) (v : Fin n) (F : List (Fin n) → Rat) :=
  sumL (walks G v) (fun (y,z) => Q G d F 24 [v,y,y,z])

def rootValue (G : SimpleGraph n) (d N : Nat) (a : Aux n) (v : Fin n) :=
  demand G N a v + D N d 1 * pathP G d v (M a)

def rootDrift (G : SimpleGraph n) (d N : Nat) (a : Aux n) (v : Fin n) :=
  demandDrift G N a v + D N d 1 * pathP G d v (mDrift G d a)

private theorem local_discharge (G : SimpleGraph n) (d : Nat) (hd : 0 < d)
    (reg : ∀ i, degree G i = d) {a : Aux n} (cube : InCube a) (v : Fin n) :
    -sumL (walks G v) (fun (y,z) => M a [v,y,y,z]) ≤
      pathP G d v (mDrift G d a) + jump G a (fun s => pathP G d v (M s)) := by
  have H := sumL_le (walks G v)
    (f := fun (y,z) => (-1)*M a [v,y,y,z])
    (g := fun (y,z) => Q G d (mDrift G d a) 24 [v,y,y,z] +
      jump G a (fun s => Q G d (M s) 24 [v,y,y,z]))
    (fun p hp => by
      obtain ⟨y,z⟩ := p
      obtain ⟨vy,yz,zv⟩ := mem_walks.mp hp
      have cnt := initial G d reg vy yz (Ne.symm zv)
      have bound := Q_drift_bound G d hd reg a (fun i => (cube i).1) 24 _ _ cnt (by simp)
      simpa only [jump, Rat.neg_mul, Rat.one_mul] using bound)
  unfold pathP
  rw [jump_sum G a (walks G v) (fun p s => Q G d (M s) 24 [v,p.1,p.1,p.2])]
  rw [sumL_mul, sumL_add] at H
  simpa only [Rat.neg_mul, Rat.one_mul] using H

theorem root_payment (G : SimpleGraph n) {N d : Nat} (hN : 0 < N) (hd : 1 ≤ d)
    (reg : ∀ i, degree G i = d) (ht : TriangleFree G) {a : Aux n} (cube : InCube a) (v : Fin n) :
    0 ≤ a v + rootDrift G d N a v + jump G a (fun s => rootValue G d N s v) := by
  let c := D N d 1
  have nonneg : 0 ≤ c := D_nonneg hN (by decide +kernel) (Rat.natCast_le_natCast.mpr hd)
  have pay := local_gain G hN hd reg ht cube v
  rw [pathSum_walks G ht] at pay
  have e : (fun p : Fin n × Fin n => a p.2*(a v*a p.1^2*c)) =
      (fun p => c*M a [v,p.1,p.1,p.2]) := by funext p; simp [M]; grind only
  change sumL (walks G v) (fun p => a p.2*(a v*(a p.1)^2*c)) ≤
    a v + demandDrift G N a v + jump G a (fun s => demand G N s v) at pay
  rw [e, sumL_mul] at pay
  have dr := Rat.mul_le_mul_of_nonneg_left (local_discharge G d hd reg cube v) nonneg
  have lin := jump_linear G a (fun s => demand G N s v) (fun s => pathP G d v (M s)) 1 c
  simp only [Rat.one_mul] at lin
  unfold rootDrift rootValue
  change 0 ≤ a v + (demandDrift G N a v+c*pathP G d v (mDrift G d a)) + _
  rw [lin]
  grind only

section
attribute [local irreducible] Q Moment.T Moment.root

theorem root_ones (G : SimpleGraph n) (d N : Nat) (hd : 4 ≤ d)
    (reg : ∀ i, degree G i = d) (hN : 0 < N) (v : Fin n) :
    g N d + ((d : Rat)*(d-1)*Moment.root d)*D N d 1 ≤ rootValue G d N (fun _ => 1) v := by
  have deg : neighbors G (fun _ => 1) v = (d : Rat) :=
    (sumL_count (List.finRange n) (G.adj v)).trans (congrArg (fun x : Nat => (x : Rat)) (reg v))
  have pos := D_nonneg (N := N) (x := (d : Rat)) (r := 1) hN (by decide +kernel)
    (Rat.natCast_le_natCast.mpr (by omega : 1 ≤ d))
  have h := sumL_le (walks G v) (f := fun _ => Moment.root d)
    (g := fun p => Q G d (M fun _ => 1) 24 [v,p.1,p.1,p.2]) (fun p hp => by
      obtain ⟨y,z⟩ := p
      obtain ⟨vy,yz,zv⟩ := mem_walks.mp hp
      have cnt := initial G d reg vy yz (Ne.symm zv)
      rw [Moment.root_eq d (by omega)]
      have eqM : M (n := n) (fun _ => 1) = fun _ => 1 := funext M_one
      rw [eqM]
      exact value_at_one G d hd reg 24 (by decide) [v,y,y,z] [v,y,z] cnt (by rfl) (by change 3 < 4; decide))
  rw [sumL_const, walks_count G d reg v, Rat.natCast_mul] at h
  have dcast : ((d-1 : Nat) : Rat) = (d : Rat)-1 := by
    have r := Rat.natCast_add (d-1) 1
    rw [Nat.sub_add_cancel (by omega)] at r; grind
  rw [dcast] at h
  change _ ≤ pathP G d v _ at h
  have mul := Rat.mul_le_mul_of_nonneg_left h pos
  unfold rootValue demand
  rw [ite_eq_right (by decide +kernel : (1 : Rat) ≠ 0), deg]
  have i1 : (1 : Rat)⁻¹ = 1 := by decide +kernel
  simp only [Rat.div_def, i1, Rat.mul_one]
  grind only

end

theorem pathP_mono (G : SimpleGraph n) (d : Nat) (hd : 0 < d) {F H : List (Fin n) → Rat}
    (h : ∀ m, F m ≤ H m) (v : Fin n) : pathP G d v F ≤ pathP G d v H := by
  apply sumL_le; intro p _; apply Q_mono G d hd h; simp

def total (w : Fin n → Nat) (f : Fin n → Rat) := vsum (fun i => (w i : Rat)*f i)
def Φ (G : SimpleGraph n) (d N : Nat) (w : Fin n → Nat) (a : Aux n) :=
  total w (rootValue G d N a)
def Φdrift (G : SimpleGraph n) (d N : Nat) (w : Fin n → Nat) (a : Aux n) :=
  total w (rootDrift G d N a)

theorem weighted_payment (G : SimpleGraph n) {d N : Nat} (hN : 0 < N) (hd : 1 ≤ d)
    (reg : ∀ i, degree G i = d) (ht : TriangleFree G) (w : Fin n → Nat) {a : Aux n}
    (cube : InCube a) :
    0 ≤ Φdrift G d N w a + vsum (fun z => a z*((w z : Rat) + Φ G d N w (eraseClosed G a z) -
      Φ G d N w a)) := by
  let V s v := rootValue G d N s v
  let B v := rootDrift G d N a v
  have pay := sumL_nonneg (List.finRange n) (fun i _ =>
    Rat.mul_nonneg (Rat.natCast_nonneg (a := w i)) (root_payment G hN hd reg ht cube i))
  have lin (i : Fin n) : (w i : Rat)*jump G a (fun s => V s i) =
      jump G a (fun s => (w i : Rat)*V s i) := by
    have eqn := jump_linear G a (fun s => V s i) (fun _ => 0) (w i) 0
    simpa only [Rat.zero_mul, Rat.add_zero] using eqn.symm
  have eqn :
      sumL (List.finRange n) (fun i => (w i : Rat)*(a i+B i+jump G a (fun s => V s i))) =
        vsum (fun i => a i*(w i : Rat)) + Φdrift G d N w a + jump G a (Φ G d N w) := by
    unfold Φdrift Φ total vsum
    rw [jump_sum G a (List.finRange n) (fun i s => (w i : Rat)*V s i)]
    rw [← sumL_add, ← sumL_add]
    apply sumL_congr; intro i _; rw [← lin]
    change (w i : Rat)*(a i+B i+_) = a i*(w i : Rat)+(w i : Rat)*B i+_
    grind only
  change 0 ≤ sumL _ (fun i => (w i : Rat)*(a i+B i+jump G a (fun s => V s i))) at pay
  rw [eqn] at pay
  have last : vsum (fun z => a z*((w z : Rat)+Φ G d N w (eraseClosed G a z)-Φ G d N w a)) =
      vsum (fun z => a z*(w z : Rat)) + jump G a (Φ G d N w) := by
    unfold jump vsum; rw [← sumL_add]
    apply sumL_congr; intro z _; grind only
  rw [last]; grind only

end FractionalChromatic
