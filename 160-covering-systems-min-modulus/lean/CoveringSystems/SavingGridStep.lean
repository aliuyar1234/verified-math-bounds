import CoveringSystems.SavingHeightGrid

namespace CoveringSystems.SavingLedger.FarBand
open DivisorModel PrimeStage

def locate (low : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0,l,_ => l
  | k+1,l,u =>
      if u≤l+1 then l else
      let m:=(l+u)/2
      if low m≤h then locate low h k m u else locate low h k l m

private theorem locate_sound (low : Nat → Nat) (h k l u : Nat) (order : l<u) (width : u-l≤2^k)
    (left : low l≤h) (right : h<low u) :
    let i:=locate low h k l u
    i<u ∧ low i≤h ∧ h<low (i+1) := by
  induction k generalizing l u with
  | zero =>
    have eq : u=l+1 := by simp only [Nat.pow_zero] at width; omega
    subst u; exact ⟨order,left,right⟩
  | succ k ih =>
    rw [locate]; split
    · rename_i thin; have eq : u=l+1 := by omega
      subst u; exact ⟨order,left,right⟩
    · rename_i thick
      rw [Nat.pow_succ] at width
      dsimp only; split
      · rename_i test; exact ih _ _ (by omega) (by omega) test right
      · rename_i test
        obtain ⟨idx,lo,hi⟩:=ih l ((l+u)/2) (by omega) (by omega) left (by omega)
        exact ⟨by omega,lo,hi⟩

def makeGrid (size fuel : Nat) (low : Nat → Nat) : Grid :=
  ⟨size,low,fun h => if low size≤h then size else locate low h fuel 0 size⟩

theorem makeGrid_located (size fuel : Nat) (low : Nat → Nat) (pos : 0<size) (wide : size≤2^fuel) :
    (makeGrid size fuel low).located := by
  intro h left right
  change low 0≤h at left; change h<low size at right
  have B:=locate_sound low h fuel 0 size pos (by omega) left right
  simpa only [Grid.Interval,makeGrid,ite_eq_right (Nat.not_le.mpr right)] using B

theorem sorted_from_adjacent {g : Grid} (adjacent : ∀ i,i<g.size → g.low i≤g.low (i+1)) : g.sorted := by
  intro i j le high
  induction le with
  | refl => exact Nat.le_refl _
  | @step n le ih => exact Nat.le_trans (ih (by omega)) (adjacent n (by omega))

private theorem stationary (K r j : Nat) (bs tail : List PrimeStage) (ds : List Nat) (v : Rat)
    (bounds : ∀ b∈bs,v≤chargeDelta K r j b ds) :
    (bs.length:Rat)*v+delta K r j tail ds≤delta K r j (bs++tail) ds := by
  induction bs with
  | nil => simp only [List.nil_append,List.length_nil,Rat.natCast_ofNat,Rat.zero_mul,Rat.zero_add]; exact Rat.le_refl
  | cons b bs ih =>
    have H:=ih (fun q hq => bounds q (by simp [hq]))
    have M:=mass_mono (law_positive b) (fun e => delta_sublist K r j (bs++tail) (sublist_extend ds b.prime e))
    have Z:=mass_mul_right (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun _ => 1) (delta K r j (bs++tail) ds)
    simp only [Rat.one_mul,Exponent.law_total] at Z
    rw [Z] at M; rw [List.cons_append,delta_step]
    have L:=bounds b (by simp)
    simp only [List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]; grind only

theorem grid_jet_step {bs tail} (B : Block bs) (stayPos : 0≤B.stay) (j : Nat)
    {g : Grid} {old new : Nat → Nat} (valid : g.Jets tail j old)
    (wide : ∀ b∈tail,13225≤b.prime ∧ 1≤b.depth) (terms : Nat) (weights : Nat → Nat)
    (bounds : ∀ k,k<terms → scaled (weights k)≤B.stay^bs.length*coefficient (bs.length:Rat) k*(Fibre.cap B.cap*B.hit)^k)
    (test : ∀ i,i≤g.size → scaled (new i)≤(bs.length:Rat)*farHinge B.cap (B.high:Rat)⁻¹ j (g.low i)+scaled (old i) ∨ scaled (new i)≤(bs.length:Rat)*farHinge B.cap (B.high:Rat)⁻¹ j (g.low i)+
      scaled (weighted terms weights (fun k => g.jet old (g.low i*2^k)))) :
    g.Jets (bs++tail) j new := by
  intro i hi r rp ds eq pos
  rcases test i hi with lower|paid
  · have oldBound:=valid i hi r rp ds eq pos
    have remain:=stationary 13225 r j bs tail ds (farHinge B.cap (B.high:Rat)⁻¹ j (g.low i)) (by
      intro b hb
      obtain ⟨l,u,c,d⟩:=B.stages b hb
      rw [←c,←eq]
      exact far_local_lower b (Nat.le_trans B.large l) u d r j rp ds pos)
    exact Rat.le_trans lower (Rat.le_trans (Rat.add_le_add_left.mpr oldBound) remain)
  · have D:=B.jet stayPos j (g.jet_sound valid wide) (fun h => scaled_nonnegative _) terms weights
      (fun h k => g.jet old (h*2^k)) bounds (fun _ _ _ => Rat.le_refl) r rp ds pos
    rw [eq] at D; exact Rat.le_trans paid D

theorem grid_gain_step {bs tail} (B : Block bs) (stayPos : 0≤B.stay)
    {g : Grid} (sort : g.sorted) (found : g.located) {old new J : Nat → Nat}
    (valid : g.Gains tail old) (jet : g.Jets tail 0 J) (wide : ∀ b∈tail,13225≤b.prime ∧ 1≤b.depth)
    (terms : Nat) (weights : Nat → Nat)
    (bounds : ∀ k,k<terms → scaled (weights k)≤B.stay^bs.length*coefficient (bs.length:Rat) k*B.hit^k)
    (test : ∀ i,i<g.size → 0<g.low i ∧
      scaled (new i)≤scaled (weighted terms weights (fun k => g.rangeMin old (g.low i*2^k) ((g.low (i+1)-1)*2^k)))+
      (bs.length:Rat)*B.stay^bs.length*B.earn (fun _ => scaled (J i)) (g.low i) (g.low (i+1)-1)) :
    g.Gains (bs++tail) new := by
  intro i ds interval pos
  obtain ⟨idx,low,hi⟩:=interval
  obtain ⟨lp,paid⟩:=test i idx
  let l:=g.low i; let u:=g.low (i+1)-1
  let inside (h : Nat) := decide (l≤h ∧ h≤u)
  let src (h : Nat) := if inside h then scaled (J i) else 0
  let upper (h : Nat) := if inside h then u else h
  let dest (h k : Nat) := if inside h then g.rangeMin old (l*2^k) (u*2^k) else 0
  have lift : Jet tail 0 src := by
    intro r rp xs px; dsimp only [src]; split
    · rename_i check
      obtain ⟨left,_⟩:=of_decide_eq_true check
      exact jet_at_le jet wide (Nat.le_of_lt idx) lp r rp xs px left
    · exact delta_nonneg ..
  have non (h : Nat) : 0≤src h := by dsimp only [src]; split <;> first | exact scaled_nonnegative _ | exact Rat.le_refl
  have enclose (h : Nat) : h≤upper h := by
    dsimp only [upper]; split
    · rename_i ok; have yes : l≤h ∧ h≤u := of_decide_eq_true ok; exact yes.2
    · exact Nat.le_refl _
  have cells (h k : Nat) (_ : k<terms) : scaled (dest h k)≤scaled (g.gain old (h*2^k)) := by
    dsimp only [dest]; split
    · rename_i ok; obtain ⟨left,right⟩:=of_decide_eq_true ok
      have L:=g.range_le sort found old (Nat.mul_le_mul_right (2^k) left) (Nat.mul_le_mul_right (2^k) right)
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr L) (by decide +kernel : 0≤(probScale:Rat)⁻¹)
    · rw [show scaled 0=0 by decide +kernel]; exact scaled_nonnegative _
  have F:=B.gain stayPos (Grid.gain_sound valid) (fun _ => scaled_nonnegative _) lift non upper enclose terms weights dest bounds cells ds pos
  have insideDS : inside ds.length=true := decide_eq_true ⟨low,by dsimp only [u]; omega⟩
  simp only [dest,upper,src,insideDS,ite_true,Block.earn] at F
  apply Rat.le_trans paid
  simpa only [Block.earn,src,insideDS,ite_true,l,u] using F

end CoveringSystems.SavingLedger.FarBand
