import CoveringSystems.CensusSummary

namespace CoveringSystems.Census.Summary
open DivisorModel Rough PrimeStage HeightAtoms StrikeGrid

abbrev unit : Nat := 2^30
abbrev probUnit : Nat := 2^64

structure Row where
  size : Nat
  point : Nat → Point
  value : Nat → Nat

def Valid (p a m : Nat) (bs : List PrimeStage) (r : Row) : Prop :=
  ∀ i,i<r.size → ∀ ds,Matches p m (r.point i) ds →
    expectation bs (fun xs => ((loss p a xs*unit:Nat):Rat)) ds ≤ (r.value i:Rat)

def normLoss (p a : Nat) (v : Point) :=
  unit*min (δScale*missing p v.first v.second) (remaining p a v.height v.first v.second)

theorem terminal_valid {p a m : Nat} (hp : 1<p) (r : Row)
    (test : ∀ i,i<r.size → normLoss p a (r.point i)≤r.value i) : Valid p a m [] r := by
  intro i hi ds h
  have B := test i hi
  unfold normLoss at B
  rw [h.height,h.first,h.second,← loss_eq hp,Nat.mul_comm] at B
  exact Rat.natCast_le_natCast.mpr B

structure Weights where
  atoms : Nat → Nat
  tails : Nat → Nat

def Weights.valid (b : PrimeStage) (w : Weights) (k : Nat) :=
  (∀ e,e<k → Exponent.atom b.u (Fibre.cap b.δ) e*(probUnit:Rat)≤(w.atoms e:Rat)) ∧
  (∀ e,e≤k → Fibre.cap b.δ*b.u^e*(probUnit:Rat)≤(w.tails e:Rat))

def Weights.check (q cap : Nat) (w : Weights) (k : Nat) :=
  let u := (q:Rat)⁻¹
  let c := Fibre.cap ((cap:Rat)/10000)
  (List.range k).all (fun e => decide (Exponent.atom u c e*(probUnit:Rat)≤(w.atoms e:Rat))) &&
  (List.range (k+1)).all (fun e => decide (c*u^e*(probUnit:Rat)≤(w.tails e:Rat)))

theorem Weights.checked {q cap k : Nat} {b : PrimeStage} (w : Weights) (prime : b.prime=q)
    (d : b.δ=(cap:Rat)/10000) (test : w.check q cap k=true) : w.valid b k := by
  obtain ⟨A,T⟩ := Bool.and_eq_true_iff.mp test
  obtain rfl := prime
  exact ⟨fun e he => d ▸ of_decide_eq_true (List.all_eq_true.mp A e (List.mem_range.mpr he)),
         fun e he => d ▸ of_decide_eq_true (List.all_eq_true.mp T e (List.mem_range.mpr (by omega)))⟩

def fallback (p a : Nat) (v : Child) := remaining p a v.height v.first v.second*unit

structure Route where
  terms : Nat
  targets : Nat

def Route.target (r : Route) (e : Nat) := field 24 r.targets e

def bound (p a : Nat) (v : Child) (r : Row) (j : Nat) :=
  if j=0 then fallback p a v else r.value (j-1)

def matchesRoute (v : Child) (r : Row) (j m : Nat) : Bool :=
  j==0 || (decide (j-1<r.size) && same v (r.point (j-1)) m)

def stepCheck (p a q n K : Nat) (w : Weights) (r : Row) (x : Point) (route : Route) (cost : Nat) :=
  let k := route.terms
  let v := evolve p q x
  decide (0<k ∧ k≤K) &&
  (List.range k).all (fun e => matchesRoute (v e) r (route.target e) n) &&
  decide (((List.range k).map (fun e => w.atoms e*bound p a (v e) r (route.target e))).sum+
    w.tails k*fallback p a (v k) ≤ cost*probUnit)

private theorem scaled_room (bs : List PrimeStage) (p a : Nat) (ds : List Nat) :
    expectation bs (fun xs => ((loss p a xs*unit:Nat):Rat)) ds≤((room p a ds*unit:Nat):Rat) := by
  simp only [Rat.natCast_mul,expectation_scale]
  exact Rat.mul_le_mul_of_nonneg_right (later_room bs p a ds) (Rat.natCast_nonneg (a:=unit))

private theorem sum_mul_nat (xs : List Nat) (f : Nat → Rat) (s : Rat) :
    (xs.map f).sum*s=(xs.map (fun x => f x*s)).sum := by
  induction xs with
  | nil => simp [Rat.zero_mul]
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Rat.add_mul,ih]

private theorem castSum (xs : List Nat) (f : Nat → Nat) :
    (((xs.map f).sum:Nat):Rat)=(xs.map (fun e => (f e:Rat))).sum := by
  induction xs with
  | nil => rfl
  | cons e xs ih => simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]

theorem step_valid {p a m n K : Nat} {b : PrimeStage} {bs : List PrimeStage} {w : Weights} {r : Row}
    (hp : 1<p) (j : 13224/p/b.prime≤m) (j2 : 13224/p^2/b.prime≤m) (shrink : n≤m)
    (depth : K≤b.depth+1) (weights : w.valid b K) (next : Valid p a n bs r)
    {x : Point} {ds : List Nat} (matched : Matches p m x ds)
    (route : Route) (cost : Nat) (check : stepCheck p a b.prime n K w r x route cost=true) :
    expectation (b::bs) (fun xs => ((loss p a xs*unit:Nat):Rat)) ds≤(cost:Rat) := by
  let k := route.terms
  let v := evolve p b.prime x
  let z (e : Nat) := if e<k then bound p a (v e) r (route.target e) else fallback p a (v k)
  obtain ⟨terms,costs⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨num,links⟩ := Bool.and_eq_true_iff.mp terms
  obtain ⟨pos,lim⟩ := of_decide_eq_true num
  have hq : 0<b.prime := by have := b.oneLt; omega
  have F (e : Nat) : fallback p a (v e)=room p a (extend b.prime ds e)*unit := by
    obtain ⟨hh,hf,hs,_⟩ := evolve_counts matched b.prime e hq j j2
    unfold fallback v; rw [hh,hf,hs,remaining_eq hp]
  let truth (e : Nat) := expectation bs (fun xs => ((loss p a xs*unit:Nat):Rat)) (extend b.prime ds e)
  have B (e : Nat) : truth e≤(z (min e k):Rat) := by
    by_cases small : e<k
    · simp only [z,Nat.min_eq_left (Nat.le_of_lt small),ite_eq_left small]
      unfold bound
      split
      · rw [F]; exact scaled_room ..
      · rename_i nz
        have accept := List.all_eq_true.mp links e (List.mem_range.mpr small)
        have valid := (Bool.or_eq_true_iff.mp accept).resolve_left (fun H => nz (beq_iff_eq.mp H))
        obtain ⟨index,h⟩ := Bool.and_eq_true_iff.mp valid
        exact next _ (of_decide_eq_true index) _ (same_sound matched b.prime e hq j j2 shrink h)
    · have le : k≤e := by omega
      simp only [z,Nat.min_eq_right le,Nat.lt_irrefl,ite_false,F]
      exact Rat.le_trans (scaled_room ..) (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right _
        (room_order (longer le b.prime ds) p a)))
  rw [expectation_step]
  have major := mass_mono (law_positive b) B
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by dsimp [k]; omega)
  have hd : i≤b.depth := by dsimp [k] at hi; omega
  have ki : k=i+1 := hi
  rw [ki,FixedLaw.folded_mean b hd (fun v => (z v:Rat)),← ki] at major
  apply Rat.le_trans major
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (by decide : 0<probUnit))
  rw [Rat.add_mul,sum_mul_nat]
  have A (e : Nat) (he : e∈List.range k) :
      Exponent.atom b.u (Fibre.cap b.δ) e*(z e:Rat)*(probUnit:Rat)≤
        ((w.atoms e*bound p a (v e) r (route.target e):Nat):Rat) := by
    have le := List.mem_range.mp he
    have h := Rat.mul_le_mul_of_nonneg_right (weights.1 _ (Nat.lt_of_lt_of_le le lim)) (Rat.natCast_nonneg (a:=z e))
    rw [Rat.natCast_mul,← show z e=bound p a (v e) r (route.target e) from ite_eq_left le]; grind only
  have T := Rat.mul_le_mul_of_nonneg_right (weights.2 _ lim) (Rat.natCast_nonneg (a:=z k))
  have C := Rat.natCast_le_natCast.mpr (of_decide_eq_true costs)
  rw [Rat.natCast_add,castSum,Rat.natCast_mul,Rat.natCast_mul] at C
  have E := FixedLaw.sum_bound A
  change _ ≤ (cost:Rat)*(probUnit:Rat)
  change _+ (w.tails k:Rat)*(fallback p a (v k):Rat)≤_ at C
  rw [← show z k=fallback p a (v k) from ite_eq_right (Nat.lt_irrefl _)] at C
  grind only

end CoveringSystems.Census.Summary
