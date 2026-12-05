import CrossingVariants.Ordering
namespace CrossingVariants

def bonusFactor (l : Line) (p : Q) (t k : Nat) :=
  total (List.range t) fun j => bonus l.a l.b j * binFactor k p j

theorem sampled_bonus_closed {l p} {t : Nat} (ha : 0 ≤ l.a) (tail : l.b ≤ l.a*(t : Q)) (hu : p < 1) (k) :
    Hweight l p k = (1-p)^k * bonusFactor l p t k := by
  have ex (i) : bonus l.a l.b i = correct (bonus l.a l.b) t i := by
    rw [correct_point]; split
    · rfl
    · rename_i h
      have hh : (t : Q) ≤ i := by exact_mod_cast (show t ≤ i by omega)
      have := Rat.mul_le_mul_of_nonneg_left hh ha; unfold bonus; grind
  unfold Hweight
  rw [bin_congr p k _ _ 0 (fun i _ => ex i)]
  unfold correct; rw [bin_total]
  have elem (j : Nat) : binomial p k (fun i => bonus l.a l.b j*atom j i) 0 =
      (1-p)^k*(bonus l.a l.b j*binFactor k p j) := by
    have H := bin_linear p (bonus l.a l.b j) 0 k (atom j) (fun _ => 0) 0
    simp only [Rat.zero_mul,Rat.add_zero] at H
    have pm := pmf_factor hu k j; unfold pmf at pm; rw [H,pm]; grind
  simp only [elem]
  simpa only [Rat.zero_mul,Rat.add_zero,bonusFactor] using
    total_linear (List.range t) ((1-p)^k) 0 (fun j => bonus l.a l.b j*binFactor k p j) (fun _ => 0)

def bonusBounds (l : Line) (p : Q) (t k : Nat) : Interval :=
  let v := bounded_power grid (1-p) k
  let c := bonusFactor l p t k
  ⟨v.lo*c,v.hi*c⟩

theorem bonus_bounds_sound {l p} {t : Nat} (ha : 0 ≤ l.a) (tail : l.b ≤ l.a*(t : Q)) (hu : p < 1)
    (k) (sign : 0 ≤ bonusFactor l p t k) :
    (bonusBounds l p t k).lo ≤ Hweight l p k ∧ Hweight l p k ≤ (bonusBounds l p t k).hi := by
  rw [sampled_bonus_closed ha tail hu]
  obtain ⟨_,lo,hi⟩ := bounded_power_sound (s := grid) (by decide) (b := 1-p) (by grind) k
  exact ⟨Rat.mul_le_mul_of_nonneg_right lo sign,Rat.mul_le_mul_of_nonneg_right hi sign⟩

def rowTest (l out : Line) (p : Q) (t h k j : Nat) : Bool :=
  let f := weightBounds l.a p t k; let ff := weightBounds l.a p t (k+1)
  let v := bonusBounds l p h j; let vv := bonusBounds l p h (j+1)
  let sl := f.lo-ff.hi; let su := f.hi-ff.lo
  let ul := v.lo-vv.hi; let uu := v.hi-vv.lo
  decide (0 < p ∧ p < 1 ∧ 0 < p^2 ∧ p^2 < 1 ∧ 0 ≤ l.a ∧ (t : Q) ≤ l.a ∧ l.a ≤ (t : Q)+1 ∧
    l.b ≤ l.a*h ∧ 0 ≤ bonusFactor l p h j ∧ 0 ≤ bonusFactor l p h (j+1) ∧
    0 < sl ∧ 0 ≤ out.a ∧ 0 ≤ out.b ∧
    2*p*su*out.a ≤ p*(f.lo+k*sl)-2*uu ∧ l.b-v.lo-j*ul ≤ 2*p*sl*out.b)

theorem certified_ordering {S l out p t h k j} (F : DrawingSemantics S) (line : Valid S l)
    (cert : rowTest l out p t h k j = true) : Valid S out := by
  obtain ⟨hp,hu,p2,p2u,ha,flo,fhi,tail,c₁,c₂,sp,oa,ob,atest,btest⟩ := of_decide_eq_true cert
  obtain ⟨f₁,f₂⟩ := weight_bounds_sound flo fhi p2 p2u k
  obtain ⟨f₃,f₄⟩ := weight_bounds_sound flo fhi p2 p2u (k+1)
  obtain ⟨h₁,h₂⟩ := bonus_bounds_sound ha tail hu j c₁
  obtain ⟨h₃,h₄⟩ := bonus_bounds_sound ha tail hu (j+1) c₂
  let f := Fweight l.a p; let v := Hweight l p
  let s := f k-f (k+1); let u := v j-v (j+1)
  let sl := stepLo l.a p t k; let su := stepHi l.a p t k
  let ul := (bonusBounds l p h j).lo-(bonusBounds l p h (j+1)).hi
  let uu := (bonusBounds l p h j).hi-(bonusBounds l p h (j+1)).lo
  have slo : sl ≤ s := by dsimp [sl,s,f,Fweight,stepLo]; grind only
  have shi : s ≤ su := by dsimp [su,s,f,Fweight,stepHi]; grind only
  have ulo : ul ≤ u := by dsimp [ul,u,v]; grind only
  have uhi : u ≤ uu := by dsimp [uu,u,v]; grind only
  change 0 < sl at sp
  have ppos : 0 ≤ 2*p := by grind
  apply ordering_rule F line ha hp (Rat.le_of_lt hu) k j out (show 0 < s by grind only)
  have ja : (0 : Q) ≤ j := by exact_mod_cast Nat.zero_le _
  have ka : (0 : Q) ≤ k := by exact_mod_cast Nat.zero_le _
  have A := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left shi ppos) oa
  have B := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left slo ppos) ob
  have K := Rat.mul_le_mul_of_nonneg_left slo ka
  have J := Rat.mul_le_mul_of_nonneg_left ulo ja
  change (weightBounds l.a p t k).lo ≤ f k at f₁
  have pK := Rat.mul_le_mul_of_nonneg_left (show (weightBounds l.a p t k).lo+k*sl ≤ f k+k*s by grind only) (Rat.le_of_lt hp)
  change 2*p*su*out.a ≤ p*((weightBounds l.a p t k).lo+k*sl)-2*uu at atest
  change l.b-(bonusBounds l p h j).lo-j*ul ≤ 2*p*sl*out.b at btest
  change 2*p*s*out.a ≤ p*(f k+k*s)-2*u ∧ l.b-v j-j*u ≤ 2*p*s*out.b
  grind only
end CrossingVariants
