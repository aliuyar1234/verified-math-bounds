import Grothendieck.RadialTable
import Grothendieck.HarmonicTable
import Lean.Elab.Term

namespace Grothendieck.Radial

def longGrid : ℕ := 2^2500
def endpoint (i : ℕ) : ℕ := Harmonic.edges[i]?.getD 0

def seedPair (i : ℕ) : GridBox × GridBox :=
  (expSeed longGrid (endpoint i) 1024 900,primitiveSeed longGrid (endpoint i) 1024 900)

/-- Numeral proposals for the 97 endpoint pairs are checked against the
integer Taylor recurrences before use in radial columns. -/
elab "seed_numeral " i:num : term => do
  let (e,p) := seedPair i.getNat
  let box (v : GridBox) := Lean.mkApp2 (Lean.mkConst ``GridBox.mk) (Lean.mkIntLit v.lower) (Lean.mkIntLit v.upper)
  let t := Lean.mkConst ``GridBox
  pure (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero]) t t (box e) (box p))

private def cachedPair : ℕ → GridBox × GridBox
  | 0 => seed_numeral 0
  | 1 => seed_numeral 1
  | 2 => seed_numeral 2
  | 3 => seed_numeral 3
  | 4 => seed_numeral 4
  | 5 => seed_numeral 5
  | 6 => seed_numeral 6
  | 7 => seed_numeral 7
  | 8 => seed_numeral 8
  | 9 => seed_numeral 9
  | 10 => seed_numeral 10
  | 11 => seed_numeral 11
  | 12 => seed_numeral 12
  | 13 => seed_numeral 13
  | 14 => seed_numeral 14
  | 15 => seed_numeral 15
  | 16 => seed_numeral 16
  | 17 => seed_numeral 17
  | 18 => seed_numeral 18
  | 19 => seed_numeral 19
  | 20 => seed_numeral 20
  | 21 => seed_numeral 21
  | 22 => seed_numeral 22
  | 23 => seed_numeral 23
  | 24 => seed_numeral 24
  | 25 => seed_numeral 25
  | 26 => seed_numeral 26
  | 27 => seed_numeral 27
  | 28 => seed_numeral 28
  | 29 => seed_numeral 29
  | 30 => seed_numeral 30
  | 31 => seed_numeral 31
  | 32 => seed_numeral 32
  | 33 => seed_numeral 33
  | 34 => seed_numeral 34
  | 35 => seed_numeral 35
  | 36 => seed_numeral 36
  | 37 => seed_numeral 37
  | 38 => seed_numeral 38
  | 39 => seed_numeral 39
  | 40 => seed_numeral 40
  | 41 => seed_numeral 41
  | 42 => seed_numeral 42
  | 43 => seed_numeral 43
  | 44 => seed_numeral 44
  | 45 => seed_numeral 45
  | 46 => seed_numeral 46
  | 47 => seed_numeral 47
  | 48 => seed_numeral 48
  | 49 => seed_numeral 49
  | 50 => seed_numeral 50
  | 51 => seed_numeral 51
  | 52 => seed_numeral 52
  | 53 => seed_numeral 53
  | 54 => seed_numeral 54
  | 55 => seed_numeral 55
  | 56 => seed_numeral 56
  | 57 => seed_numeral 57
  | 58 => seed_numeral 58
  | 59 => seed_numeral 59
  | 60 => seed_numeral 60
  | 61 => seed_numeral 61
  | 62 => seed_numeral 62
  | 63 => seed_numeral 63
  | 64 => seed_numeral 64
  | 65 => seed_numeral 65
  | 66 => seed_numeral 66
  | 67 => seed_numeral 67
  | 68 => seed_numeral 68
  | 69 => seed_numeral 69
  | 70 => seed_numeral 70
  | 71 => seed_numeral 71
  | 72 => seed_numeral 72
  | 73 => seed_numeral 73
  | 74 => seed_numeral 74
  | 75 => seed_numeral 75
  | 76 => seed_numeral 76
  | 77 => seed_numeral 77
  | 78 => seed_numeral 78
  | 79 => seed_numeral 79
  | 80 => seed_numeral 80
  | 81 => seed_numeral 81
  | 82 => seed_numeral 82
  | 83 => seed_numeral 83
  | 84 => seed_numeral 84
  | 85 => seed_numeral 85
  | 86 => seed_numeral 86
  | 87 => seed_numeral 87
  | 88 => seed_numeral 88
  | 89 => seed_numeral 89
  | 90 => seed_numeral 90
  | 91 => seed_numeral 91
  | 92 => seed_numeral 92
  | 93 => seed_numeral 93
  | 94 => seed_numeral 94
  | 95 => seed_numeral 95
  | 96 => seed_numeral 96
  | _ => (⟨0,0⟩,⟨0,0⟩)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block0 : ∀ j : Fin 8, cachedPair (0+j.val)=seedPair (0+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block1 : ∀ j : Fin 8, cachedPair (8+j.val)=seedPair (8+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block2 : ∀ j : Fin 8, cachedPair (16+j.val)=seedPair (16+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block3 : ∀ j : Fin 8, cachedPair (24+j.val)=seedPair (24+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block4 : ∀ j : Fin 8, cachedPair (32+j.val)=seedPair (32+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block5 : ∀ j : Fin 8, cachedPair (40+j.val)=seedPair (40+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block6 : ∀ j : Fin 8, cachedPair (48+j.val)=seedPair (48+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block7 : ∀ j : Fin 8, cachedPair (56+j.val)=seedPair (56+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block8 : ∀ j : Fin 8, cachedPair (64+j.val)=seedPair (64+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block9 : ∀ j : Fin 8, cachedPair (72+j.val)=seedPair (72+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block10 : ∀ j : Fin 8, cachedPair (80+j.val)=seedPair (80+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block11 : ∀ j : Fin 8, cachedPair (88+j.val)=seedPair (88+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block12 : ∀ j : Fin 1, cachedPair (96+j.val)=seedPair (96+j.val) := by decide +kernel

private theorem cachedPair_eq (i : Fin 97) : cachedPair i.val=seedPair i.val := by
  let j : Fin 8 := ⟨i.val%8,Nat.mod_lt _ (by decide)⟩
  by_cases h0 : i.val/8=0
  · have he : i.val=0+j.val := by dsimp [j]; omega
    exact he ▸ block0 j
  by_cases h1 : i.val/8=1
  · have he : i.val=8+j.val := by dsimp [j]; omega
    exact he ▸ block1 j
  by_cases h2 : i.val/8=2
  · have he : i.val=16+j.val := by dsimp [j]; omega
    exact he ▸ block2 j
  by_cases h3 : i.val/8=3
  · have he : i.val=24+j.val := by dsimp [j]; omega
    exact he ▸ block3 j
  by_cases h4 : i.val/8=4
  · have he : i.val=32+j.val := by dsimp [j]; omega
    exact he ▸ block4 j
  by_cases h5 : i.val/8=5
  · have he : i.val=40+j.val := by dsimp [j]; omega
    exact he ▸ block5 j
  by_cases h6 : i.val/8=6
  · have he : i.val=48+j.val := by dsimp [j]; omega
    exact he ▸ block6 j
  by_cases h7 : i.val/8=7
  · have he : i.val=56+j.val := by dsimp [j]; omega
    exact he ▸ block7 j
  by_cases h8 : i.val/8=8
  · have he : i.val=64+j.val := by dsimp [j]; omega
    exact he ▸ block8 j
  by_cases h9 : i.val/8=9
  · have he : i.val=72+j.val := by dsimp [j]; omega
    exact he ▸ block9 j
  by_cases h10 : i.val/8=10
  · have he : i.val=80+j.val := by dsimp [j]; omega
    exact he ▸ block10 j
  by_cases h11 : i.val/8=11
  · have he : i.val=88+j.val := by dsimp [j]; omega
    exact he ▸ block11 j
  have he : i.val=96 := by omega
  rw [he]; exact block12 0

def cachedBases (i : ℕ) : Bases :=
  let a := cachedPair i
  let b := cachedPair (i+1)
  ⟨a.1,b.1,b.2.sub a.2⟩

theorem cachedBases_eq (i : Fin 96) :
    cachedBases i.val=bases longGrid (endpoint i.val) (endpoint (i.val+1)) 1024 900 := by
  have ha := cachedPair_eq i.castSucc
  have hb := cachedPair_eq i.succ
  change cachedPair i.val=_ at ha
  change cachedPair (i.val+1)=_ at hb
  simp only [cachedBases,ha,hb,seedPair,bases,Fin.val_castSucc,Fin.val_succ]

end Grothendieck.Radial
