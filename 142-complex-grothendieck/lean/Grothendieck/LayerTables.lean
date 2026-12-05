import Grothendieck.LayerEvaluation
import Grothendieck.ColumnAggregation
import Grothendieck.NumeralArrays

namespace Grothendieck.Harmonic

def strongCov : CovNumbers := ⟨250,228,3,false⟩
def mildCov : CovNumbers := ⟨40,3,1,true⟩

structure LayerBlock (c : CovNumbers) (cols : Array ℤ) (cut start size : ℕ) where
  words : Array ℤ
  checked : ∀ i : Fin size, words[i.val]?.getD 0=layerWord c cols cut (start+i.val)

open Lean in
elab "layer_values " mild:num cols:ident cut:num start:num size:num : term => do
  let c := if mild.getNat==1 then mildCov else strongCov
  let a ← NumeralArrays.ints cols (2*cut.getNat)
  let vs := (List.range size.getNat).map fun i => mkIntLit (layerWord c a cut.getNat (start.getNat+i))
  Meta.mkArrayLit (mkConst ``Int) vs

syntax "layer_block " ident num ident num num num : command

open Lean in
macro_rules
  | `(layer_block $name:ident $mild:num $cols:ident $cut:num $start:num $size:num) => do
    let c ← if mild.getNat==1 then `(mildCov) else `(strongCov)
    let w := mkIdent (name.getId.appendAfter "_words")
    let nums ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      noncomputable def $w : Array ℤ := layer_values $mild:num $cols $cut:num $start:num $size:num)
    let cert ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      noncomputable def $name : LayerBlock $c $cols $cut $start $size := ⟨$w,by
        intro i; fin_cases i <;> decide +kernel⟩)
    pure (Lean.mkNullNode #[nums,cert])

end Grothendieck.Harmonic
