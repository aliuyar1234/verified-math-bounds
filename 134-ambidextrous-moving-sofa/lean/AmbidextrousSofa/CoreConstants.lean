import AmbidextrousSofa.CoreAreas

namespace AmbidextrousSofa
open Set Ordered Ordered.Reference Schedule

def coreFq (i : Fin 44) : ℚ := 1/co (retainedIndex i)-1
def coreGq (i : Fin 44) : ℚ := 1/si (retainedIndex i)-1

theorem cast_coreFq (i : Fin 44) : (coreFq i:ℝ)=coreF i := by simp [coreFq,coreF]
theorem cast_coreGq (i : Fin 44) : (coreGq i:ℝ)=coreG i := by simp [coreGq,coreG]

def rawRat (r : ℚ) : Frac := ⟨r.num,r.den,by exact_mod_cast r.den_pos⟩
theorem rawRat_val (r : ℚ) : (rawRat r).val=(r:ℝ) := by
  change (r.num:ℝ)/(r.den:ℝ)=(r:ℝ)
  exact Rat.cast_def r |>.symm

def offsetSpeed : Fin 44 ⊕ Fin 44 → Frac :=
  Sum.elim (fun i => rawRat (coreGq i)) (fun i => rawRat (coreFq i))
def coreNraw := qVariation (referenceAt 0).qSlope offsetSpeed offsetSpeed (nodes 43)

private theorem variation_self {α : Type*} (s v : α → ℝ) (ls : List α) :
    firstVariation s v v ls=2*dirichletPath s v ls := by
  induction ls using List.twoStepInduction with
  | nil => simp [firstVariation,dirichletPath]
  | singleton a => simp [firstVariation,dirichletPath]
  | cons_cons a b bs _ ih =>
    simp only [firstVariation,dirichletPath,ih b,div_mul_eq_div_div]
    ring

theorem coreN_value : coreNraw.val=2*D coreSlope coreCot coreF coreG := by
  have ht (i) := congrArg (fun q : ℚ => (q:ℝ)) (retained_schedule 0 i).1
  have hn (i) := congrArg (fun q : ℚ => (q:ℝ)) (retained_schedule 0 i).2
  simp only [Frac.cast_rational,Rat.cast_div] at ht hn
  have s : (fun i => ((referenceAt 0).qSlope i).val)=Sum.elim (fun i => -(coreCot i)) coreSlope := by
    funext j
    cases j with
    | inl i => exact (Frac.val_neg _).trans (congrArg Neg.neg (hn i))
    | inr i => exact ht i
  have v : (fun i => (offsetSpeed i).val)=Sum.elim coreG coreF := by
    funext j
    cases j with
    | inl i => exact (rawRat_val _).trans (cast_coreGq i)
    | inr i => exact (rawRat_val _).trans (cast_coreFq i)
  rw [coreNraw,qVariation_val,s,v,variation_self]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem numeric_core_constants :
    let k := coreNraw-(413:Frac)/250
    Frac.lt 0 k=true ∧ Frac.lt ((4+k)*((61:Frac)/100)*((61:Frac)/100)) 20=true ∧
    (1/10:ℚ)<si (retainedIndex 0)/co (retainedIndex 0) ∧
    (61/100:ℚ)^2<4*(si (retainedIndex 0)/co (retainedIndex 0)) := by decide +kernel

theorem core_constants :
    let k := 2*D coreSlope coreCot coreF coreG-413/250
    0<k ∧ (4+k)*(61/100:ℝ)^2<20 ∧ 1/10<coreSlope 0 ∧ (61/100:ℝ)^2<4*coreSlope 0 := by
  obtain ⟨ka,kb,ta,tb⟩ := numeric_core_constants
  have kA := Frac.lt_true.mp ka
  have kB := Frac.lt_true.mp kb
  have v413 : Frac.val 413=413 := Frac.val_nat 413
  have v250 : Frac.val 250=250 := Frac.val_nat 250
  have v61 : Frac.val 61=61 := Frac.val_nat 61
  have v100 : Frac.val 100=100 := Frac.val_nat 100
  have v4 : Frac.val 4=4 := Frac.val_nat 4
  have v20 : Frac.val 20=20 := Frac.val_nat 20
  simp only [Frac.val_zero,Frac.val_sub,Frac.val_div,v413,v250,coreN_value] at kA
  simp only [Frac.val_sub,Frac.val_div,Frac.val_mul,Frac.val_add,v413,v250,v61,v100,v4,v20,coreN_value] at kB
  have tA := (Rat.cast_lt (K:=ℝ)).mpr ta
  have tB := (Rat.cast_lt (K:=ℝ)).mpr tb
  push_cast at tA tB
  refine ⟨kA,?_,tA,tB⟩
  rw [pow_two,← mul_assoc]
  exact kB

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem core_increment_table : ∀ i j : Fin 44, i<j →
    0≤coreFq j-coreFq i ∧ coreFq j-coreFq i ≤
      si (retainedIndex j)/co (retainedIndex j)-si (retainedIndex i)/co (retainedIndex i) ∧
    0≤coreGq i-coreGq j ∧ coreGq i-coreGq j ≤
      co (retainedIndex i)/si (retainedIndex i)-co (retainedIndex j)/si (retainedIndex j) := by decide +kernel

theorem core_increment {i j : Fin 44} (h : i<j) :
    0≤coreF j-coreF i ∧ coreF j-coreF i ≤ coreSlope j-coreSlope i ∧
    0≤coreG i-coreG j ∧ coreG i-coreG j ≤ coreCot i-coreCot j := by
  have hh := core_increment_table i j h
  simp only [coreSlope,coreCot,←cast_coreFq,←cast_coreGq]
  exact_mod_cast hh

end AmbidextrousSofa
