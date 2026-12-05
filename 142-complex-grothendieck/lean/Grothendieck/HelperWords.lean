import Grothendieck.HelperInput

namespace Grothendieck.Harmonic

def helperBits (den N : ℕ) := ((4*den).log2+1)*N+2

private theorem helperBits_budget (den N : ℕ) : (4*(den:ℤ))^N<2^(helperBits den N-1) := by
  let d := 4*den
  have hh : d<2^(d.log2+1) := Nat.lt_log2_self
  have h := Nat.pow_le_pow_left hh.le N
  rw [← pow_mul] at h
  have he : helperBits den N-1=(d.log2+1)*N+1 := by unfold helperBits d; omega
  rw [he,pow_succ]
  have h' : (4*(den:ℤ))^N≤2^((d.log2+1)*N) := by exact_mod_cast h
  have hp : (0:ℤ)<2^((d.log2+1)*N) := by positivity
  omega

def fullHelperWord (cs : Array ℚ) (pos : Bool) : ℤ :=
  let den := helperDen cs
  helperWord (helperBits den 719) 719 den (helperTerms cs pos)

def Row.helperInput : Row → Array ℚ
  | .helper cs => cs
  | .angular .. => #[]

structure HelperEncoding (cs : Array ℚ) (pos : Bool) where
  word : ℤ
  checked : word=fullHelperWord cs pos

def HelperEncoding.factor {cs : Array ℚ} {pos : Bool} (encoding : HelperEncoding cs pos) (n : ℕ) : ℚ :=
  let den := helperDen cs
  let bits := helperBits den 719
  (getDigit (2^bits) (2^(bits-1)) encoding.word n:ℚ)/(4*(den:ℚ))^719

theorem HelperEncoding.factor_correct {cs : Array ℚ} {pos : Bool} (encoding : HelperEncoding cs pos)
    (hc : (Row.helper cs).Valid) (hi : (Row.helper cs).integralHelper) (n : Fin 720) :
    encoding.factor n.val=helperFactor cs pos n.val := by
  unfold HelperEncoding.factor
  rw [encoding.checked]
  exact helperWord_correct _ _ _ (by unfold helperBits; omega) hi.1 _ cs hc pos (helperTerms_map cs pos hi)
    (helperBits_budget _ _) n

syntax "helper_encoding " ident num term : command

open Lean in
macro_rules
  | `(helper_encoding $name:ident $i:num $pos:term) => do
    let wordName := mkIdent (name.getId.appendAfter "_word")
    let w ← `(noncomputable def $wordName : ℤ := by_elab
      pure (Lean.mkIntLit (fullHelperWord (rows $i).helperInput $pos)))
    let cert ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      noncomputable def $name : HelperEncoding (rows $i).helperInput $pos :=
        ⟨$wordName,by decide +kernel⟩)
    pure (Lean.mkNullNode #[w,cert])

end Grothendieck.Harmonic
