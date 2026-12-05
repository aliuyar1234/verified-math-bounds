import Grothendieck.HelperWords
import Grothendieck.BinaryHorner
import Grothendieck.StoredInteger

namespace Grothendieck.Harmonic

def hornerPiece (modulus : ℤ) (step : ℤ → ℤ) (c : ℕ → ℤ) (tail : ℤ) : ℕ → ℕ → ℤ
  | 0,_ => tail
  | n+1,d => (c d+step (hornerPiece modulus step c tail n (d+1)))%modulus

theorem hornerPiece_join (M : ℤ) (step : ℤ → ℤ) (c : ℕ → ℤ) (len n start : ℕ) :
    hornerPiece M step c (hornerMod M step c n (start+len)) len start=
      hornerMod M step c (len+n) start := by
  induction len generalizing start with
  | zero => simp [hornerPiece]
  | succ len ih =>
    rw [hornerPiece,show start+(len+1)=start+1+len by omega,ih,show len+1+n=len+n+1 by omega,hornerMod]

def helperState (cs : Array ℚ) (pos : Bool) (start : ℕ) :=
  let den := helperDen cs
  let bits := helperBits den 719
  let step (w : ℤ) := sparseMultiply bits w (helperTerms cs pos)
  hornerMod (((2:ℤ)^bits)^720) step (fun d => scalarInt d*(4*(den:ℤ))^(719-d)) (720-start) start

def helperPiece (cs : Array ℚ) (pos : Bool) (start len : ℕ) (tail : ℤ) :=
  let den := helperDen cs
  let bits := helperBits den 719
  let step (w : ℤ) := sparseMultiply bits w (helperTerms cs pos)
  hornerPiece (((2:ℤ)^bits)^720) step (fun d => scalarInt d*(4*(den:ℤ))^(719-d)) tail len start

structure HelperPoint (cs : Array ℚ) (pos : Bool) (d : ℕ) where
  word : ℤ
  correct : word=helperState cs pos d

def HelperPoint.endPoint (cs : Array ℚ) (pos : Bool) : HelperPoint cs pos 720 := ⟨0,rfl⟩

def HelperPoint.extend {cs : Array ℚ} {pos : Bool} (d len : ℕ) (hd : d+len≤720)
    (tail : HelperPoint cs pos (d+len)) (w : ℤ) (hw : w=helperPiece cs pos d len tail.word) : HelperPoint cs pos d :=
  ⟨w,by rw [hw,tail.correct]; unfold helperPiece helperState; rw [hornerPiece_join,show len+(720-(d+len))=720-d by omega]⟩

def finishHelper (cs : Array ℚ) (w : ℤ) :=
  let bits := helperBits (helperDen cs) 719
  (w+offset (2^bits) (2^(bits-1)) 720)%((2:ℤ)^bits)^720

def HelperPoint.encoding {cs : Array ℚ} {pos : Bool} (x : HelperPoint cs pos 0) : HelperEncoding cs pos :=
  ⟨finishHelper cs x.word,by
    simp only [x.correct,finishHelper,fullHelperWord,helperWord,helperCode,helperState,Nat.sub_zero]⟩

open Lean Elab Term in
elab "piece_numeral " row:num pos:num start:num len:num tail:term : term => do
  let t ← storedInt (← elabTerm tail (some (mkConst ``Int)))
  let i : Fin 17 := ⟨row.getNat%17,Nat.mod_lt _ (by decide)⟩
  return mkIntLit (helperPiece (rows i).helperInput (pos.getNat != 0) start.getNat len.getNat t)

syntax "chunked_helper " ident num num num : command

open Lean in
macro_rules
  | `(chunked_helper $name:ident $row:num $pos:num $step:num) => do
    if row.getNat≥17 || step.getNat==0 then Macro.throwError "invalid helper row or block size"
    let flag ← if pos.getNat==0 then `(false) else `(true)
    let mut cmds := #[]
    let mut tail := mkIdent (name.getId.appendAfter "_end")
    cmds := cmds.push (← `(def $tail := HelperPoint.endPoint (rows $row).helperInput $flag))
    let mut right := 720
    for _ in [0:(720+step.getNat-1)/step.getNat] do
      let length := min right step.getNat
      let lo := right-length
      let d := Syntax.mkNumLit lo.repr
      let len := Syntax.mkNumLit length.repr
      let point := mkIdent (name.getId.appendAfter ("_p"++toString lo))
      let word := mkIdent (name.getId.appendAfter ("_w"++toString lo))
      cmds := cmds.push (← `(noncomputable def $word : ℤ := piece_numeral $row:num $pos:num $d:num $len:num ($tail).word))
      cmds := cmds.push (← `(set_option maxHeartbeats 0 in
        set_option maxRecDepth 8192 in
        noncomputable def $point : HelperPoint (rows $row).helperInput $flag $d :=
          HelperPoint.extend $d $len (by decide) $tail $word (by decide +kernel)))
      right := lo
      tail := point
    let output ← `(noncomputable def $name : HelperEncoding (rows $row).helperInput $flag := ($tail).encoding)
    pure (Lean.mkNullNode (cmds.push output))

end Grothendieck.Harmonic
