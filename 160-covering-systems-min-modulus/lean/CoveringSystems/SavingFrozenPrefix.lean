import CoveringSystems.SavingPrimeSchedule
import CoveringSystems.SavingSmoothBudget
import CoveringSystems.SavingShape

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel PrimeStage Census.Summary HeightAtoms

theorem adds_divisors (f : List Nat → Rat) (mono : ∀ {xs ys},xs.Sublist ys → f xs≤f ys)
    (bs : List PrimeStage) (ds : List Nat) : f ds≤expectation bs f ds := by
  induction bs generalizing ds with
  | nil => exact Rat.le_refl
  | cons b bs ih =>
    rw [expectation_step]
    have M:=mass_mono (law_positive b) (f:=fun _ => f ds) (g:=fun e => expectation bs f (extend b.prime ds e))
      (fun e => Rat.le_trans (mono (sublist_extend ds b.prime e)) (ih _))
    have Z:=mass_mul_right (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun _ => 1) (f ds)
    simp only [Rat.one_mul,Exponent.law_total] at Z; rwa [Z] at M

theorem frozen_budget {r k limit pivot lo hi q a H earlier quote : Nat} (base : List Nat) (pos : ∀ d∈base,0<d)
    (rp : 0<r) (low : 28≤pivot) (later : pivot≤lo) (order : lo≤hi) (high : hi≤100003) (depth : 60≤H)
    (single : Middle.keys lo hi=[(q,a)]) (cap : a≤5000) (g : Geometry) (wt : Nat → Nat)
    (law : Good g wt (R4.between 28 pivot H)) (positive : ∀ i,i<g.size → 0<g.height i)
    (unique : ((List.range g.size).map g.height).Nodup)
    (payment : quote≤subtotal g wt (model (upTo base) q a base.length r k limit))
    (before : Budget r k limit lo H earlier base) : Budget r k limit hi H (earlier+quote) base := by
  let pre:=R4.between 28 pivot H
  let m:=stencil (r:Rat)⁻¹ k limit
  have pm : Positive m := by intro z hz; obtain ⟨i,_,rfl⟩:=List.mem_map.mp hz; exact Rat.pow_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr rp)))
  have wide (x : PrimeStage) (hx : x∈pre) : 29≤x.prime := by
    obtain ⟨p,h,he⟩:=List.mem_filterMap.mp hx
    have left:=(List.mem_range'_1.mp h).1; rw [(R4.entry_info he).1]; omega
  obtain ⟨b,eq,pkey,_,rate,bd⟩:=Broad.single high depth single
  have mem : b∈R4.between lo hi H := by rw [eq]; simp
  obtain ⟨p,hp,he⟩:=List.mem_filterMap.mp mem; have ip:=(R4.entry_info he).1; have start:=(List.mem_range'_1.mp hp).1
  let f:=localLayered m r b
  have grow {ds xs : List Nat} (sub : ds.Sublist xs) : f ds≤f xs := mass_mono pm (fun i => charge_delta_sublist 13225 r i b sub)
  have extend:=expectation_ordered pre pos (g:=expectation (R4.between pivot lo H) f) (fun xs _ => adds_divisors f grow _ xs)
  rw [←expectation_concat] at extend
  change expectation pre f base≤expectation (R4.between 28 pivot H++R4.between pivot lo H) f base at extend
  rw [←StrikeGrid.between_append low later] at extend
  have localBound:=at_stage base pos pre wide g wt law positive unique b (by omega) cap rate bd r k limit rp
  rw [pkey] at localBound
  have P:=Rat.le_trans (Rat.natCast_le_natCast.mpr payment) (Rat.le_trans localBound (Rat.mul_le_mul_of_nonneg_left extend Rat.natCast_nonneg))
  unfold Budget at before ⊢
  rw [StrikeGrid.between_append (Nat.le_trans low later) order H,eq,layered_append,
    show Layered m r [b]=localLayered m r b from funext (single_layered m r b),Rat.mul_add,Rat.natCast_add]
  exact Rat.le_trans (Rat.add_le_add_right.mpr before) (Rat.add_le_add_left.mpr P)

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

theorem transfer_frozen {n cut left pivot lo hi q a H : Nat} (keys : Nat → Sample) (supports : rangeOK (checkSubjects keys) 0 n=true)
    (low : 28≤pivot) (later : pivot≤lo) (order : lo≤hi) (high : hi≤100003) (depth : 60≤H) (single : Middle.keys lo hi=[(q,a)]) (cap : a≤5000)
    (first : 13224/q≤cut) (second : 13224/q^2≤cut) (g : Geometry) (wt : Nat → Nat) (law : Good g wt (R4.between 28 pivot H))
    (positive : ∀ i,i<g.size → 0<g.height i) (unique : ((List.range g.size).map g.height).Nodup)
    (old new : Nat → Nat) (checked : rangeOK (checkAdd keys g wt q a old new) 0 n=true)
    (prev : Transfer keys n cut left lo H old) : Transfer keys n cut left hi H new := by
  intro i ix base bp shape start earlier
  have before:=prev i ix base bp shape start earlier
  obtain ⟨p,_⟩:=Bool.and_eq_true_iff.mp (each supports i ix)
  have receipt:=of_decide_eq_true (each checked i ix)
  let s:=keys i
  change new i≤old i+subtotal g wt (model (upTo s.core) q a s.core.length s.inserted s.layers 3) at receipt
  rw [model_shape s base cut q a shape first second] at receipt
  let cost:=subtotal g wt (model (upTo base) q a base.length s.inserted s.layers 3)
  have B:=frozen_budget (earlier:=start+old i) (quote:=cost) base bp (of_decide_eq_true p) low later order high depth single cap
    g wt law positive unique (Nat.le_refl _) before
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr (by change start+new i≤(start+old i)+cost; dsimp only [cost]; omega)) B

end CoveringSystems.SavingLedger.RoughStage
