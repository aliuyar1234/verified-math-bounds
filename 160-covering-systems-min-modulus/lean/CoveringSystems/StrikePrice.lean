import CoveringSystems.StrikeGrid

namespace CoveringSystems.StrikeGrid
open DivisorModel Rough

def raw (pre : List PrimeStage) (p a : Nat) : Rat :=
  heightHinge pre 10000 ((a*(p-1) : Nat) : Rat) / (((10000-a)*(p-1) : Nat) : Rat)

def credit (pre : List PrimeStage) (p a : Nat) : Rat :=
  expectation pre (fun ds => (clipped p a ds : Rat)) [1] / (((10000-a)*den p : Nat) : Rat)

private theorem hinge_split {p : Nat} (hp : 1 ≤ p) (a : Nat) (ds : List Nat) :
    hinge p a (load p ds) + clipped p a ds = hinge p a (ds.length*p^2) := by
  have he := load_add_excluded hp ds
  have h := Nat.mul_le_mul_left δScale (show load p ds ≤ ds.length*p^2 by omega)
  have hc := clipped_exact hp a ds
  unfold hinge at *; omega

private theorem rawHinge (p a h : Nat) :
    ((hinge p a (h*p^2) : Nat) : Rat) =
      max 0 (10000*(h : Rat)-((a*(p-1) : Nat) : Rat))*((p^2 : Nat) : Rat) := by
  have he : hinge p a (h*p^2)=(10000*h-a*(p-1))*p^2 := by
    unfold hinge den
    rw [Nat.sub_mul (10000*h) (a*(p-1)) (p^2)]; simp [δScale,Nat.mul_assoc]
  rw [he,Rat.natCast_mul]
  congr 1
  by_cases h0 : a*(p-1) ≤ 10000*h
  · have H := Rat.natCast_le_natCast.mpr h0
    have he := congrArg (fun z : Nat => (z : Rat)) (Nat.sub_add_cancel h0)
    rw [Rat.natCast_add] at he
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] at he H
    grind
  · have H := Rat.natCast_le_natCast.mpr (Nat.le_of_not_ge h0)
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h0)]
    rw [Rat.natCast_mul] at H
    grind

theorem scalar_with_credit (pre : List PrimeStage) (b : PrimeStage) (hp : 29 ≤ b.prime)
    {a : Nat} (ha : a ≤ 5000) (hs : b.δ=(a : Rat)/10000) :
    expectation pre (priced b) [1]+credit pre b.prime a ≤ raw pre b.prime a := by
  let p := b.prime
  let D := (10000-a)*den p
  let d := (10000-a)*(p-1)
  have hd : 0 < d := Nat.mul_pos (by omega) (by dsimp [p]; omega)
  have hdD : D=d*p^2 := by dsimp [D,d,den]; rw [Nat.mul_assoc]
  have hD : 0 < (D : Rat) := Rat.natCast_pos.mpr (hdD ▸ Nat.mul_pos hd (Nat.pow_pos (by dsimp [p]; omega)))
  have he := expectation_ordered pre (ds := [1]) (by simp)
    (f := fun ds => priced b ds*(D : Rat)+(clipped p a ds : Rat))
    (g := fun ds => (max 0 (10000*(ds.length : Rat)-((a*(p-1) : Nat) : Rat)))*((p^2 : Nat) : Rat))
    (by intro ds pos
        have h1 := priced_debit b hp (by omega : a<10000) hs ds pos
        have h2 := congrArg (fun n : Nat => (n : Rat)) (debit_split (by dsimp [p]; omega : 1 ≤ p) a ds)
        have h3 := congrArg (fun n : Nat => (n : Rat)) (hinge_split (by dsimp [p]; omega : 1 ≤ p) a ds)
        rw [Rat.natCast_add] at h2 h3
        rw [← rawHinge]
        dsimp only [D,p] at *; grind only)
  rw [expectation_add,expectation_scale,expectation_scale] at he
  apply Rat.le_of_mul_le_mul_right _ hD
  change (_+_/ (D : Rat))*(D : Rat) ≤ heightHinge pre 10000 _/(d : Rat)*(D : Rat)
  rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt hD)]
  have heq (x : Rat) : x/(d : Rat)*(D : Rat)=x*((p^2 : Nat) : Rat) := by
    rw [hdD,Rat.natCast_mul d (p^2),← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hd))]
  rw [heq]; exact he

theorem raw_bound {pre : List PrimeStage} {r : Row} (v : Valid pre r) {p a : Nat} (hp : 1 < p)
    (ha : a ≤ 5000) (small : a*(p-1)/10000+1 < width) :
    raw pre p a*scale ≤ (price r p a : Rat) := by
  let d := (10000-a)*(p-1)
  have hd : 0 < d := Nat.mul_pos (by omega) (by omega)
  refine Rat.le_trans ?_ (roundUp hd (x := (interp r 10000 (a*(p-1)) : Rat)/(d : Rat))
    (by rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hd))]; exact Rat.le_refl))
  have h := interp_bound v (by decide : 0 < 10000) small
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hd)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hd))]
  unfold raw
  change _/(d : Rat)*(scale : Rat)*(d : Rat) ≤ _
  calc
    _ = (heightHinge pre 10000 ((a*(p-1) : Nat) : Rat)/(d : Rat)*(d : Rat))*(scale : Rat) := by grind only
    _ ≤ _ := by rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hd))]; exact h

end CoveringSystems.StrikeGrid
