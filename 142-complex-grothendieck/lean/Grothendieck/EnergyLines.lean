import Grothendieck.AngularColumns

namespace Grothendieck.Harmonic

set_option exponentiation.threshold 800

def tickRadix : ℤ := 2^200

private theorem scale_divisor (u m : ℕ) : Radial.orderScale u m^2≤(u+1).ascFactorial m := by
  let d := (u+1).ascFactorial m
  have hd : 0<d := Nat.ascFactorial_pos u m
  change (2^d.log2.div2)^2≤d
  rw [← pow_mul,Nat.div2_val]
  exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_mul_le_self d.log2 2)).trans (Nat.log2_self_le hd.ne')

private theorem rawDigit_small (word : ℤ) (j : ℕ) : (getDigit productRadix productBias word j).natAbs≤2^319 := by
  have hp : 0<productRadix := by decide
  have hh := Int.emod_lt_of_pos (word/productRadix^j) hp
  have hl := Int.emod_nonneg (word/productRadix^j) hp.ne'
  unfold getDigit productBias
  change _<2*(2:ℤ)^319 at hh
  omega

theorem quantizedEnergy_digit_bound (word : ℤ) (j u m v h : ℕ) :
    (quantizedEnergy (getDigit productRadix productBias word j) u m v h:ℤ)<2^193 := by
  let a := (getDigit productRadix productBias word j).natAbs
  let l := (u+1).ascFactorial m
  let r := (v+1).ascFactorial h
  let d := (denominator*Radial.shortGrid^2)^2
  have hd : 0<d := by decide +kernel
  have hl : 0<l := Nat.ascFactorial_pos _ _
  have hr : 0<r := Nat.ascFactorial_pos _ _
  change (↑((a^2*Radial.orderScale u m^2*Radial.orderScale v h^2*energyGrid)/(d*l*r)):ℤ)<(2:ℤ)^193
  norm_cast
  apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.mul_pos hd hl) hr)).2
  have hc : (2^319:ℕ)^2*energyGrid<2^193*d := by decide +kernel
  calc
    _ ≤ (2^319)^2*l*r*energyGrid := Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left (rawDigit_small word j) _) (scale_divisor u m)) (scale_divisor v h))
    _ = ((2^319)^2*energyGrid)*(l*r) := by ring
    _ < (2^193*d)*(l*r) := Nat.mul_lt_mul_of_pos_right hc (Nat.mul_pos hl hr)
    _ = _ := by ring

theorem quantizedEnergy_small (word : ℤ) (j u m v h : ℕ) :
    (quantizedEnergy (getDigit productRadix productBias word j) u m v h:ℤ)<tickRadix :=
  (quantizedEnergy_digit_bound word j u m v h).trans (by decide)

def energyLine (m v h : ℕ) : ℕ → ℕ → ℤ → ℤ
  | 0,_,_ => 0
  | n+1,u,w => (quantizedEnergy (w%productRadix-productBias) u m v h:ℤ)+
      tickRadix*energyLine m v h n (u+1) (w/productRadix)

private theorem nextDigit (w : ℤ) (j : ℕ) :
    getDigit productRadix productBias (w/productRadix) j=getDigit productRadix productBias w (j+1) := by
  unfold getDigit
  rw [pow_succ',Int.ediv_ediv_of_nonneg (by decide : 0≤productRadix)]

private theorem energyLine_pack (m v h n u : ℕ) (w : ℤ) : energyLine m v h n u w=
    packVector tickRadix (fun j : Fin n => (quantizedEnergy (getDigit productRadix productBias w j.val) (u+j.val) m v h:ℤ)) := by
  induction n generalizing u w with
  | zero => simp [energyLine,packVector,pack]
  | succ n ih =>
    rw [energyLine,ih]
    conv_rhs => rw [packVector,List.ofFn_succ,pack]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    have hz : getDigit productRadix productBias w 0=w%productRadix-productBias := by simp [getDigit]
    rw [hz]
    apply congrArg (fun x : ℤ => (quantizedEnergy (w%productRadix-productBias) u m v h:ℤ)+tickRadix*x)
    unfold packVector
    apply congrArg (pack tickRadix)
    apply congrArg List.ofFn
    funext j
    rw [nextDigit]
    rw [show u+1+j.val=u+(j.val+1) by omega]

theorem energyLine_digit (m v h n u : ℕ) (word : ℤ) (j : Fin n) :
    getDigit tickRadix 0 (energyLine m v h n u word) j.val=
    (quantizedEnergy (getDigit productRadix productBias word j.val) (u+j.val) m v h:ℤ) := by
  let f (z : Fin n) : ℤ := quantizedEnergy (getDigit productRadix productBias word z.val) (u+z.val) m v h
  have hh (c : ℤ) (hc : c∈List.ofFn f) : 0≤c+0 ∧ c+0<tickRadix := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨by dsimp [f]; positivity,by simpa only [add_zero,f] using quantizedEnergy_small word i.val (u+i.val) m v h⟩
  have hz (d : ℕ) : offset tickRadix 0 d=0 := by
    induction d with
    | zero => rfl
    | succ d ih => simp only [offset,ih,mul_zero,add_zero]
  have he := unpack tickRadix 0 (by decide) (List.ofFn f) hh j.val (by simp)
  rw [energyLine_pack]
  simpa only [packVector,List.length_ofFn,hz,add_zero,List.getElem_ofFn,f] using he

end Grothendieck.Harmonic
