import CoveringSystems.SavingFast
import CoveringSystems.SavingPermutation

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel Census.Summary HeightAtoms

def SameShape (key : Sample) (base : List Nat) (cut : Nat) :=
  key.core.length=base.length ∧ ∀ i,i≤cut → upTo key.core i=upTo base i

private theorem model_shape (s : Sample) (base : List Nat) (cut p a : Nat) (matchShape : SameShape s base cut)
    (first : 13224/p≤cut) (second : 13224/p^2≤cut) :
    model (upTo s.core) p a s.core.length s.inserted s.layers 3=model (upTo base) p a base.length s.inserted s.layers 3 := by
  obtain ⟨len,agree⟩:=matchShape
  rw [len]
  funext w
  have counts (m : Nat) (small : m≤cut) : envelope (upTo s.core) w m=envelope (upTo base) w m := by
    unfold envelope; rw [agree m small,agree (m/29) (Nat.le_trans (Nat.div_le_self ..) small)]
  have eq (i : Nat) : col p (base.length*w) s.inserted (envelope (upTo s.core) w) i =
      col p (base.length*w) s.inserted (envelope (upTo base) w) i := by
    unfold col; rw [counts _ (Nat.le_trans (Nat.div_le_self ..) first),counts _ (Nat.le_trans (Nat.div_le_self ..) second)]
  have same := funext eq
  unfold model price inc; simp only [same]

def Transfer (keys : Nat → Sample) (n cut left right H : Nat) (pay : Nat → Nat) :=
  ∀ i,i<n → ∀ base,(∀ d∈base,0<d) → SameShape (keys i) base cut → ∀ start,
    Budget (keys i).inserted (keys i).layers 3 left H start base →
    Budget (keys i).inserted (keys i).layers 3 right H (start+pay i) base

theorem transfer_start (keys : Nat → Sample) (n cut left H : Nat) : Transfer keys n cut left left H (fun _ => 0) :=
  fun _ _ _ _ _ _ old => old

theorem transfer_step {n cut left lo hi q a H : Nat} (keys : Nat → Sample) (supports : rangeOK (checkSubjects keys) 0 n=true)
    (low : 28≤lo) (order : lo≤hi) (high : hi≤100003) (depth : 60≤H) (single : Middle.keys lo hi=[(q,a)]) (cap : a≤5000)
    (first : 13224/q≤cut) (second : 13224/q^2≤cut) (g : Geometry) (wt : Nat → Nat) (law : Good g wt (R4.between 28 lo H))
    (positive : ∀ i,i<g.size → 0<g.height i) (unique : ((List.range g.size).map g.height).Nodup)
    (old new : Nat → Nat) (checked : rangeOK (checkAdd keys g wt q a old new) 0 n=true)
    (prev : Transfer keys n cut left lo H old) : Transfer keys n cut left hi H new := by
  intro i ix base bp shape start earlier
  have before:=prev i ix base bp shape start earlier
  obtain ⟨p,_⟩:=Bool.and_eq_true_iff.mp (each supports i ix)
  have receipt := of_decide_eq_true (each checked i ix)
  let s:=keys i
  change new i≤old i+subtotal g wt (model (upTo s.core) q a s.core.length s.inserted s.layers 3) at receipt
  rw [model_shape s base cut q a shape first second] at receipt
  let cost:=subtotal g wt (model (upTo base) q a base.length s.inserted s.layers 3)
  have B:=budget_step (earlier:=start+old i) (quote:=cost) base bp (of_decide_eq_true p) low order high depth single cap
    g wt law positive unique (Nat.le_refl _) before
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr (by change start+new i≤(start+old i)+cost; dsimp only [cost]; omega)) B

theorem budget_enlarge {r k limit hi hi' H amount : Nat} {base : List Nat}
    (lo : 28≤hi) (le : hi≤hi') (bound : Budget r k limit hi H amount base) : Budget r k limit hi' H amount base := by
  let m:=stencil (r:Rat)⁻¹ k limit
  have sub : (R4.between 28 hi H).Sublist (R4.between 28 hi' H) := by
    rw [StrikeGrid.between_append lo le]; exact List.sublist_append_left ..
  have pos : Positive m := by
    intro z hz; obtain ⟨i,_,rfl⟩:=List.mem_map.mp hz
    exact Rat.pow_nonneg (by by_cases h : r=0; subst r; decide +kernel; exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))))
  have lift := mass_mono pos (fun i => delta_subschedule 13225 r i sub base)
  exact Rat.le_trans bound (Rat.mul_le_mul_of_nonneg_left lift (Rat.natCast_nonneg (a:=W)))

end CoveringSystems.SavingLedger.RoughStage
