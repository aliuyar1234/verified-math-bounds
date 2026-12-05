import Grothendieck.LayerTables

namespace Grothendieck.Harmonic

def layerEntry (w : ℤ) (d : ℕ) := (w >>> (200*(d/2)))%(2^200)

def scanLayer (mask : ℕ) (p q : ℤ → ℤ) : List ℤ → ℕ → ℤ×ℤ
  | [],_ => (0,1)
  | w::ws,d =>
    match scanLayer mask p q ws (d+1) with
    | (a,b) => (lowBits mask (p a+layerEntry w d*b),lowBits mask (q b))

private theorem scanLayer_eq (mask : ℕ) (p q : ℤ → ℤ) (f : ℕ → ℤ) (l : List ℤ) (d : ℕ)
    (hf : ∀ i : Fin l.length, layerEntry l[i.val] (d+i.val)=f (d+i.val)) :
    scanLayer mask p q l d=layerState mask p q f l.length d := by
  induction l generalizing d with
  | nil => rfl
  | cons w ws ih =>
    have h₀ := hf ⟨0, by simp⟩
    simp only [List.getElem_cons_zero,Nat.add_zero] at h₀
    have h₁ (i : Fin ws.length) : layerEntry ws[i.val] (d+1+i.val)=f (d+1+i.val) := by
      rw [show d+1+i.val=d+(i.val+1) by omega]
      exact hf ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩
    simp only [scanLayer,List.length_cons,layerState,ih (d+1) h₁,h₀]

def sequentialLayerWord (c : CovNumbers) (cols : Array ℤ) (cut j : ℕ) : ℤ :=
  let t := 2*j+1
  let size := cut-j
  let bits := angularBits c.den t
  let mask : ℕ := 2^(bits*size)-1
  let p := linearStep bits (linearConstant c.den c.p false) (linearSlope c.p false)
  let q := linearStep bits (linearConstant c.den c.q c.neg) (linearSlope c.q c.neg)
  let vals := (cols.toList.take (t+1)).reverse
  let state := scanLayer mask p q vals 0
  lowBits mask (state.1+geometricBias (2^bits) (2^(bits-1)) size)

theorem sequentialLayerWord_eq (c : CovNumbers) (cols : Array ℤ) {cut j : ℕ}
    (hj : j<cut) (hc : 2*cut≤cols.size) :
    sequentialLayerWord c cols cut j=layerWord c cols cut j := by
  let t := 2*j+1
  let vals := (cols.toList.take (t+1)).reverse
  have ht : t+1≤cols.size := by dsimp [t]; omega
  have hlen : vals.length=t+1 := by simp [vals,Nat.min_eq_left ht]
  have entry (i : Fin vals.length) :
      layerEntry vals[i.val] (0+i.val)=fastColumnEnergy cols (0+i.val) (t-(0+i.val)) := by
    have hi : i.val<t+1 := lt_of_lt_of_eq i.isLt hlen
    have hb : t-i.val<cols.size := by omega
    have hpar : (i.val+(t-i.val))%2=1 := by dsimp [t] at *; omega
    simp only [Nat.zero_add,fastColumnEnergy,hpar,↓reduceIte,Array.getElem?_eq_getElem hb,Option.getD_some,
      layerEntry,vals,List.getElem_reverse,List.length_take,Array.length_toList,Nat.min_eq_left ht,
      List.getElem_take,Array.getElem_toList,Nat.add_sub_cancel]
  unfold sequentialLayerWord layerWord
  change lowBits _ ((scanLayer _ _ _ vals 0).1+_) = _
  rw [scanLayer_eq _ _ _ (fun d => fastColumnEnergy cols d (t-d)) vals 0 entry,hlen]

open Lean in
elab "sequential_layer_values " mild:num cols:ident cut:num start:num size:num : term => do
  let c := if mild.getNat==1 then mildCov else strongCov
  let a ← NumeralArrays.ints cols (2*cut.getNat)
  let vs := (List.range size.getNat).map fun i => mkIntLit (sequentialLayerWord c a cut.getNat (start.getNat+i))
  Meta.mkArrayLit (mkConst ``Int) vs

syntax "sequential_layer_block " ident num ident num num num : command

open Lean in
macro_rules
  | `(sequential_layer_block $name:ident $mild:num $cols:ident $cut:num $start:num $size:num) => do
    let c ← if mild.getNat==1 then `(mildCov) else `(strongCov)
    let w := mkIdent (name.getId.appendAfter "_words")
    let nums ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      noncomputable def $w : Array ℤ := sequential_layer_values $mild:num $cols $cut:num $start:num $size:num)
    let cert ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      noncomputable def $name : LayerBlock $c $cols $cut $start $size := ⟨$w,by
        intro i
        apply Eq.trans _ (sequentialLayerWord_eq $c $cols (by omega) (by decide))
        fin_cases i <;> decide +kernel⟩)
    pure (Lean.mkNullNode #[nums,cert])

end Grothendieck.Harmonic
