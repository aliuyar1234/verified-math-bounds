import CoveringSystems.SavingPacket

namespace CoveringSystems.SavingLedger
open DivisorModel PrimeStage

private theorem far_column (b : PrimeStage) (big : 13225≤b.prime) (depth : 1≤b.depth) (d : Nat) (hd : 0<d) :
    localLoad 13225 d b=localLoad 13225 1 b := by
  have p := b.oneLt
  have extended : 13225≤d*b.prime := Nat.le_trans big (by simpa using Nat.mul_le_mul_right b.prime hd)
  have L := Geometric.localLoad_exact b (by omega) depth hd
  have R := Geometric.localLoad_exact b (by omega) depth (show 0<1 by decide)
  have eq : Geometric.roughColumn b d=Geometric.roughColumn b 1 := by
    simp only [Geometric.roughColumn,Rough.column,Rough.cutoff,ite_eq_left extended,Nat.one_mul,ite_eq_left big]
  rw [eq] at L; grind only

theorem far_linear (b : PrimeStage) (big : 13225≤b.prime) (depth : 1≤b.depth) (ds : List Nat) (pos : ∀ t∈ds,0<t) :
    linearValue (fun i => localLoad 13225 i b) ds=(ds.length:Rat)*localLoad 13225 1 b := by
  induction ds with
  | nil => simp [linearValue,Rat.zero_mul]
  | cons d ds ih =>
    have I := ih (fun q hq => pos q (by simp [hq])); have atd := far_column b big depth d (pos d (by simp))
    change localLoad 13225 d b +linearValue (fun i => localLoad 13225 i b) ds=_
    rw [atd,I,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]; grind only

def farHinge (δ α : Rat) (j h : Nat) :=
  Fibre.cap δ*min ((h:Rat)*α) (max 0 (((j+2:Nat):Rat)*((h:Rat)*α)-δ))

theorem far_charge (b : PrimeStage) (big : 13225≤b.prime) (depth : 1≤b.depth) (r j : Nat) (rp : 0<r)
    (ds : List Nat) (pos : ∀ t∈ds,0<t) : chargeDelta 13225 r j b ds=farHinge b.δ (localLoad 13225 1 b) j ds.length := by
  unfold chargeDelta
  rw [far_linear b big depth _ (positive_extend rp pos _),far_linear b big depth _ (positive_extend rp pos _),length_extend,length_extend]
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
  let U:=localLoad 13225 1 b
  let x:=(ds.length:Rat)*((j:Rat)+1)*U
  let y:=(ds.length:Rat)*U
  have nn : 0≤y := Rat.mul_nonneg (Rat.natCast_nonneg (a:=ds.length)) (load_nonneg 13225 1 b)
  have id : (ds.length:Rat)*((j:Rat)+1+1)*U=x+y := by dsimp [x,y]; grind only
  rw [id,hinge_increment _ x y nn]
  unfold farHinge; simp only [Rat.natCast_add,Rat.natCast_ofNat]
  have eq : x+y=((j:Rat)+2)*((ds.length:Rat)*U) := by dsimp [x,y]; grind only
  rw [eq]

private theorem min_scale (a b k : Rat) (pos : 0≤k) : min a b*k=min (a*k) (b*k) := by
  by_cases le : a≤b
  · have H := Rat.mul_le_mul_of_nonneg_right le pos; grind
  · have H := Rat.mul_le_mul_of_nonneg_right (show b≤a by grind) pos; grind

private theorem max_scale (a k : Rat) (pos : 0≤k) : max 0 a*k=max 0 (a*k) := by
  by_cases le : a≤0
  · have H := Rat.mul_le_mul_of_nonneg_right le pos; grind
  · have H := Rat.mul_nonneg (show 0≤a by grind) pos; grind

private theorem far_scale (b : PrimeStage) (α : Rat) (j h v : Nat) (le : h≤v) :
    farHinge b.δ α j h*(v:Rat)≤farHinge b.δ α j v*(h:Rat) := by
  have scale (x y : Nat) : farHinge b.δ α j x*(y:Rat)=Fibre.cap b.δ*min ((x:Rat)*α*(y:Rat))
      (max 0 ((((j+2:Nat):Rat)*((x:Rat)*α)-b.δ)*(y:Rat))) := by
    unfold farHinge; rw [Rat.mul_assoc,min_scale _ _ _ (Rat.natCast_nonneg (a:=y)),max_scale _ _ (Rat.natCast_nonneg (a:=y))]
  rw [scale,scale]; apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt (Fibre.cap_pos b.delta_lt))
  have H := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr le) b.δNonneg
  have same : (h:Rat)*α*(v:Rat)=(v:Rat)*α*(h:Rat) := by grind only
  have lt : (((j+2:Nat):Rat)*((h:Rat)*α)-b.δ)*(v:Rat)≤(((j+2:Nat):Rat)*((v:Rat)*α)-b.δ)*(h:Rat) := by grind only
  rw [same]; grind

theorem far_increment_scale {r j : Nat} (rp : 0<r) (bs : List PrimeStage) (region : ∀ b∈bs,13225≤b.prime ∧ 1≤b.depth)
    (xs ys : List Nat) (px : ∀ d∈xs,0<d) (py : ∀ d∈ys,0<d) (le : xs.length≤ys.length) :
    delta 13225 r j bs xs*(ys.length:Rat)≤delta 13225 r j bs ys*(xs.length:Rat) := by
  induction bs generalizing xs ys with
  | nil => change (0-0)*_≤(0-0)*_; grind only
  | cons b bs ih =>
    obtain ⟨big,depth⟩:=region b (by simp)
    have h := far_scale b (localLoad 13225 1 b) j _ _ le
    rw [delta_step,delta_step,far_charge b big depth _ _ rp xs px,far_charge b big depth _ _ rp ys py]
    let law:=Exponent.law b.u (Fibre.cap b.δ) b.depth
    have point (e : Nat) : delta 13225 r j bs (extend b.prime xs e)*(ys.length:Rat)≤
        delta 13225 r j bs (extend b.prime ys e)*(xs.length:Rat) := by
      have I := ih (fun q hq => region q (by simp [hq])) (extend b.prime xs e) (extend b.prime ys e)
        (positive_extend (by have := b.oneLt; omega) px e) (positive_extend (by have := b.oneLt; omega) py e)
        (by rw [length_extend,length_extend]; exact Nat.mul_le_mul_right _ le)
      rw [length_extend,length_extend,Rat.natCast_mul,Rat.natCast_mul,← Rat.mul_assoc,← Rat.mul_assoc] at I
      exact Rat.le_of_mul_le_mul_right I (Rat.natCast_pos.mpr (Nat.succ_pos e))
    have M := mass_mono (law_positive b) point
    rw [mass_mul_right,mass_mul_right] at M; grind only

end CoveringSystems.SavingLedger
