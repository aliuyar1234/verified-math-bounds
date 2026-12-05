import Grothendieck.IntegerColumns
import Grothendieck.EndpointSeeds
import Lean.Elab.Term

namespace Grothendieck.Radial

def columnCount (m : ℕ) := min 610 (611-m)

private def proposeFrom (g a2 b2 unit2 m : ℕ) : ℕ → ℕ → State → ℕ
  | _,0,_ => 0
  | u,count+1,t =>
    let center := (t.interval.lower+t.interval.upper)*shortGrid/(2*(g:ℤ)*orderScale u m)
    let digit := (center+2^(digitBits-1)).toNat
    digit+(proposeFrom g a2 b2 unit2 m (u+1) count (integerUpdate a2 b2 unit2 u m t) <<< digitBits)

def proposeColumn (i m : ℕ) : ℕ :=
  let a := endpoint i
  let b := endpoint (i+1)
  let t := state longGrid ((a:ℚ)/1024) ((b:ℚ)/1024) (cachedBases i) m 0
  proposeFrom longGrid (a^2) (b^2) (1024^2) m 0 (columnCount m) t

/-- Elaboration supplies a numeral candidate. The independent Boolean interval
check is the proof that connects its digits to the Gaussian integrals. -/
elab "column_numeral " i:num m:num : term =>
  pure (Lean.mkNatLit (proposeColumn i.getNat m.getNat))

structure CertifiedColumn (i m : ℕ) where
  word : ℕ
  checked : fastCheckFrom longGrid (endpoint i^2) (endpoint (i+1)^2) (1024^2) m 0 (columnCount m) word
    (state longGrid ((endpoint i:ℚ)/1024) ((endpoint (i+1):ℚ)/1024) (cachedBases i) m 0)=true

private theorem edge_budget (i : Fin 97) : 2*((endpoint i.val:ℝ)/1024)^2≤(900:ℕ)+1 := by
  have hh : ∀ i : Fin 97, 2*((endpoint i.val:ℚ)/1024)^2≤901 := by decide +kernel
  have h := (Rat.cast_le (K:=ℝ)).2 (hh i)
  push_cast at h
  norm_num at h ⊢
  exact h

theorem CertifiedColumn.contains {i : Fin 96} {m : ℕ} (v : CertifiedColumn i.val m) {u : ℕ}
    (hu : u<columnCount m) :
    (GridBox.mk (columnDigit v.word u-1) (columnDigit v.word u+2)).Contains shortGrid
      (cell ((endpoint i.val:ℝ)/1024) ((endpoint (i.val+1):ℝ)/1024) u m/(orderScale u m:ℝ)) := by
  have hb := bases_valid longGrid (endpoint i.val) (endpoint (i.val+1)) 1024 900 (by decide)
    (edge_budget i.castSucc) (edge_budget i.succ)
  rw [← cachedBases_eq i] at hb
  have hb' : (cachedBases i.val).Valid longGrid (((endpoint i.val:ℚ)/1024):ℚ) (((endpoint (i.val+1):ℚ)/1024):ℚ) := by
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Nat.cast_ofNat] using hb
  have hh := state_valid ((endpoint i.val:ℚ)/1024) ((endpoint (i.val+1):ℚ)/1024) longGrid hb' m 0
  have hinit : (state longGrid ((endpoint i.val:ℚ)/1024) ((endpoint (i.val+1):ℚ)/1024) (cachedBases i.val) m 0).Valid
      ((endpoint i.val:ℝ)/1024) ((endpoint (i.val+1):ℝ)/1024) longGrid 0 m := by
    simpa only [State.Valid,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using hh
  simpa only [Nat.zero_add,Nat.cast_ofNat] using fastCheck_correct _ _ 1024 longGrid m 0 _ _ (by decide)
    (by decide +kernel) hinit v.checked hu

end Grothendieck.Radial
