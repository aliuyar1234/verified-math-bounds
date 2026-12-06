import CoveringSystems.SavingNaturalOrder
import CoveringSystems.FoldedLedger

namespace CoveringSystems.SavingLedger.Smooth
open DivisorModel PrimeStage RoughStage

def Word (r k : Nat) (bs : List PrimeStage) (ds : List Nat) (v : Nat) :=
  (v:Rat)≤(W:Rat)*Layered (stencil (r:Rat)⁻¹ k 3) r bs ds

theorem stencil_positive {r : Nat} (rp : 0<r) (k : Nat) : Positive (stencil (r:Rat)⁻¹ k 3) := by
  intro z hz; obtain ⟨i,_,rfl⟩:=List.mem_map.mp hz
  exact Rat.pow_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr rp)))

theorem word_zero {r : Nat} (rp : 0<r) (k : Nat) (bs : List PrimeStage) (ds : List Nat) : Word r k bs ds 0 :=
  Rat.mul_nonneg (Rat.natCast_nonneg (a:=W)) (layered_nonnegative _ (stencil_positive rp k) r bs ds)

private theorem span_le (p : Nat) (ds : List Nat) {i j : Nat} (le : i≤j) : (extend p ds i).Sublist (extend p ds j) := by
  induction le with
  | refl => exact List.Sublist.refl _
  | step h ih => exact ih.trans (List.sublist_append_left ..)

theorem word_sublist {r k v : Nat} {bs : List PrimeStage} {ds xs : List Nat} (rp : 0<r) (sub : ds.Sublist xs)
    (bound : Word r k bs ds v) : Word r k bs xs v := by
  have cmp:=mass_mono (stencil_positive rp k) (fun i => delta_sublist 13225 r i bs sub)
  exact Rat.le_trans bound (Rat.mul_le_mul_of_nonneg_left cmp (Rat.natCast_nonneg (a:=W)))

theorem word_sort {r k v : Nat} {bs : List PrimeStage} (ds : List Nat) {xs : List Nat}
    (eq : sortNaturals ds=xs) (bound : Word r k bs xs v) : Word r k bs ds v := by
  have perm:=sort_perm ds; rw [eq] at perm
  have same:=same_of_perm perm
  have deltaEq (i : Nat) : delta 13225 r i bs xs=delta 13225 r i bs ds := by
    unfold delta; rw [scalar_same (same_extend same r (i+1)),scalar_same (same_extend same r i)]
  have M:=mass_congr (stencil (r:Rat)⁻¹ k 3) deltaEq
  unfold Word Layered layers at bound ⊢; rwa [←M]

def short (p : Nat) (xs : List Nat) := linearValue (fun d => Geometric.finite 13225 d p (p:Rat)⁻¹ 20) xs

private theorem finite_le (b : PrimeStage) (d n m : Nat) (le : n≤m) :
    Geometric.finite 13225 d b.prime b.u n≤Geometric.finite 13225 d b.prime b.u m := by
  induction n generalizing d m with
  | zero => exact weight_nonneg _ _ (fun _ => Rat.pow_nonneg (Rat.le_of_lt b.u_pos))
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Geometric.finite_step,Geometric.finite_step]
      apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt b.u_pos)
      exact Rat.add_le_add_left.mpr (ih (d*b.prime) m (by omega))

def localPrice (r k q a : Nat) (ds : List Nat) :=
  let δ:=(a:Rat)/10000
  mass (stencil (r:Rat)⁻¹ k 3) (fun j =>
    let x:=short q (extend r ds j)
    let y:=short q (ds.map (·*r^(j+1)))
    Fibre.cap δ*min y (max 0 (x+y-δ)))

theorem local_sound {r : Nat} (rp : 0<r) (k a : Nat) (b : PrimeStage) (rate : b.δ=(a:Rat)/10000)
    (depth : 20≤b.depth+1) (ds : List Nat) :
    localPrice r k b.prime a ds≤localLayered (stencil (r:Rat)⁻¹ k 3) r b ds := by
  have L (xs : List Nat) : short b.prime xs≤linearValue (fun d => localLoad 13225 d b) xs :=
    FixedLaw.sum_bound (fun d _ => finite_le b d 20 (b.depth+1) depth)
  apply mass_mono (stencil_positive rp k); intro j
  dsimp only; rw [←rate]; exact charge_delta_lower 13225 r j b ds _ _ (L _) (L _)

def mix (q a z x y : Nat) : Rat :=
  let u:=(q:Rat)⁻¹
  let c:=Fibre.cap ((a:Rat)/10000)
  (1-c*u)*z+c*(1-u)*u*x+c*u^2*y

private theorem mix_bound {r k a z x y : Nat} (rp : 0<r) (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat)
    (rate : b.δ=(a:Rat)/10000) (depth : 1≤b.depth)
    (Z : Word r k bs ds z) (X : Word r k bs (extend b.prime ds 1) x) (Y : Word r k bs (extend b.prime ds 2) y) :
    mix b.prime a z x y≤(W:Rat)*expectation [b] (Layered (stencil (r:Rat)⁻¹ k 3) r bs) ds := by
  let f (e : Nat) := if e=0 then (z:Rat) else if e=1 then (x:Rat) else (y:Rat)
  let m:=stencil (r:Rat)⁻¹ k 3
  let g (e : Nat):=Layered m r bs (extend b.prime ds e)
  have terms (e : Nat) : f (min e 2)≤g e*(W:Rat) := by
    rw [Rat.mul_comm (g e)]
    cases e with
    | zero => exact Z
    | succ e => cases e with
      | zero => exact X
      | succ e =>
        have more:=word_sublist (xs:=extend b.prime ds (e+2)) rp (span_le b.prime ds (by omega : 2≤e+2)) Y
        rw [Nat.min_eq_right (by omega : 2≤e+1+1)]
        exact more
  have total:=mass_mono (law_positive b) terms
  rw [FixedLaw.folded_mean b (k:=1) depth f,mass_mul_right] at total
  have eq : expectation [b] (Layered m r bs) ds=mass (Exponent.law b.u (Fibre.cap b.δ) b.depth) g := expectation_step ..
  change mix b.prime a z x y≤(W:Rat)*expectation [b] (Layered m r bs) ds
  rw [eq,Rat.mul_comm (W:Rat)]
  apply Rat.le_trans _ total
  dsimp only [mix,f]
  simp only [show List.range (1+1)=[0,1] from rfl,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Exponent.atom,Nat.reduceEqDiff,ite_true,ite_false,Rat.pow_one,Rat.add_zero,←rate]
  exact Rat.le_refl

theorem step {r k a z x y v : Nat} (rp : 0<r) (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat)
    (rate : b.δ=(a:Rat)/10000) (depth : 20≤b.depth+1)
    (Z : Word r k bs ds z) (X : Word r k bs (extend b.prime ds 1) x) (Y : Word r k bs (extend b.prime ds 2) y)
    (test : (v:Rat)≤(W:Rat)*localPrice r k b.prime a ds+mix b.prime a z x y) : Word r k (b::bs) ds v := by
  have C:=Rat.mul_le_mul_of_nonneg_left (local_sound rp k a b rate depth ds) (Rat.natCast_nonneg (a:=W))
  have M:=mix_bound rp b bs ds rate (by omega) Z X Y
  unfold Word; rw [show b::bs=[b]++bs from rfl,layered_append,single_layered,Rat.mul_add]
  grind only

end CoveringSystems.SavingLedger.Smooth
