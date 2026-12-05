import Grothendieck.Lookup
import Grothendieck.LeadingData

namespace Grothendieck.Harmonic.Leading

private def agrees (k : ℕ) (m : Bool) : Prop :=
  digit k m = getDigit radix bias (packedRow k) (if m then 49 else 48)

private instance (k : ℕ) (m : Bool) : Decidable (agrees k m) := by unfold agrees; infer_instance

set_option maxHeartbeats 0 in
private theorem block0 : ∀ j : Fin 32, ∀ m : Bool, agrees (0+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block1 : ∀ j : Fin 32, ∀ m : Bool, agrees (32+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block2 : ∀ j : Fin 32, ∀ m : Bool, agrees (64+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block3 : ∀ j : Fin 32, ∀ m : Bool, agrees (96+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block4 : ∀ j : Fin 32, ∀ m : Bool, agrees (128+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block5 : ∀ j : Fin 32, ∀ m : Bool, agrees (160+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block6 : ∀ j : Fin 32, ∀ m : Bool, agrees (192+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block7 : ∀ j : Fin 32, ∀ m : Bool, agrees (224+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block8 : ∀ j : Fin 32, ∀ m : Bool, agrees (256+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block9 : ∀ j : Fin 32, ∀ m : Bool, agrees (288+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block10 : ∀ j : Fin 32, ∀ m : Bool, agrees (320+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block11 : ∀ j : Fin 32, ∀ m : Bool, agrees (352+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block12 : ∀ j : Fin 32, ∀ m : Bool, agrees (384+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block13 : ∀ j : Fin 32, ∀ m : Bool, agrees (416+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block14 : ∀ j : Fin 32, ∀ m : Bool, agrees (448+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block15 : ∀ j : Fin 32, ∀ m : Bool, agrees (480+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block16 : ∀ j : Fin 32, ∀ m : Bool, agrees (512+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block17 : ∀ j : Fin 32, ∀ m : Bool, agrees (544+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block18 : ∀ j : Fin 32, ∀ m : Bool, agrees (576+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block19 : ∀ j : Fin 32, ∀ m : Bool, agrees (608+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block20 : ∀ j : Fin 32, ∀ m : Bool, agrees (640+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block21 : ∀ j : Fin 32, ∀ m : Bool, agrees (672+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block22 : ∀ j : Fin 32, ∀ m : Bool, agrees (704+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block23 : ∀ j : Fin 32, ∀ m : Bool, agrees (736+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block24 : ∀ j : Fin 32, ∀ m : Bool, agrees (768+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block25 : ∀ j : Fin 32, ∀ m : Bool, agrees (800+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block26 : ∀ j : Fin 32, ∀ m : Bool, agrees (832+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block27 : ∀ j : Fin 32, ∀ m : Bool, agrees (864+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block28 : ∀ j : Fin 32, ∀ m : Bool, agrees (896+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block29 : ∀ j : Fin 32, ∀ m : Bool, agrees (928+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block30 : ∀ j : Fin 32, ∀ m : Bool, agrees (960+j.val) m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block31 : ∀ j : Fin 32, ∀ m : Bool, agrees (992+j.val) m := by decide +kernel
private theorem lastRow : ∀ m : Bool, agrees 1024 m := by decide +kernel

theorem digit_correct (k : ℕ) (hk : k<1025) (m : Bool) :
    digit k m = getDigit radix bias (packedRow k) (if m then 49 else 48) := by
  let j : Fin 32 := ⟨k%32,Nat.mod_lt _ (by decide)⟩
  by_cases h0 : k/32=0
  · have he : k=0+j.val := by dsimp [j]; omega
    exact he ▸ block0 j m
  by_cases h1 : k/32=1
  · have he : k=32+j.val := by dsimp [j]; omega
    exact he ▸ block1 j m
  by_cases h2 : k/32=2
  · have he : k=64+j.val := by dsimp [j]; omega
    exact he ▸ block2 j m
  by_cases h3 : k/32=3
  · have he : k=96+j.val := by dsimp [j]; omega
    exact he ▸ block3 j m
  by_cases h4 : k/32=4
  · have he : k=128+j.val := by dsimp [j]; omega
    exact he ▸ block4 j m
  by_cases h5 : k/32=5
  · have he : k=160+j.val := by dsimp [j]; omega
    exact he ▸ block5 j m
  by_cases h6 : k/32=6
  · have he : k=192+j.val := by dsimp [j]; omega
    exact he ▸ block6 j m
  by_cases h7 : k/32=7
  · have he : k=224+j.val := by dsimp [j]; omega
    exact he ▸ block7 j m
  by_cases h8 : k/32=8
  · have he : k=256+j.val := by dsimp [j]; omega
    exact he ▸ block8 j m
  by_cases h9 : k/32=9
  · have he : k=288+j.val := by dsimp [j]; omega
    exact he ▸ block9 j m
  by_cases h10 : k/32=10
  · have he : k=320+j.val := by dsimp [j]; omega
    exact he ▸ block10 j m
  by_cases h11 : k/32=11
  · have he : k=352+j.val := by dsimp [j]; omega
    exact he ▸ block11 j m
  by_cases h12 : k/32=12
  · have he : k=384+j.val := by dsimp [j]; omega
    exact he ▸ block12 j m
  by_cases h13 : k/32=13
  · have he : k=416+j.val := by dsimp [j]; omega
    exact he ▸ block13 j m
  by_cases h14 : k/32=14
  · have he : k=448+j.val := by dsimp [j]; omega
    exact he ▸ block14 j m
  by_cases h15 : k/32=15
  · have he : k=480+j.val := by dsimp [j]; omega
    exact he ▸ block15 j m
  by_cases h16 : k/32=16
  · have he : k=512+j.val := by dsimp [j]; omega
    exact he ▸ block16 j m
  by_cases h17 : k/32=17
  · have he : k=544+j.val := by dsimp [j]; omega
    exact he ▸ block17 j m
  by_cases h18 : k/32=18
  · have he : k=576+j.val := by dsimp [j]; omega
    exact he ▸ block18 j m
  by_cases h19 : k/32=19
  · have he : k=608+j.val := by dsimp [j]; omega
    exact he ▸ block19 j m
  by_cases h20 : k/32=20
  · have he : k=640+j.val := by dsimp [j]; omega
    exact he ▸ block20 j m
  by_cases h21 : k/32=21
  · have he : k=672+j.val := by dsimp [j]; omega
    exact he ▸ block21 j m
  by_cases h22 : k/32=22
  · have he : k=704+j.val := by dsimp [j]; omega
    exact he ▸ block22 j m
  by_cases h23 : k/32=23
  · have he : k=736+j.val := by dsimp [j]; omega
    exact he ▸ block23 j m
  by_cases h24 : k/32=24
  · have he : k=768+j.val := by dsimp [j]; omega
    exact he ▸ block24 j m
  by_cases h25 : k/32=25
  · have he : k=800+j.val := by dsimp [j]; omega
    exact he ▸ block25 j m
  by_cases h26 : k/32=26
  · have he : k=832+j.val := by dsimp [j]; omega
    exact he ▸ block26 j m
  by_cases h27 : k/32=27
  · have he : k=864+j.val := by dsimp [j]; omega
    exact he ▸ block27 j m
  by_cases h28 : k/32=28
  · have he : k=896+j.val := by dsimp [j]; omega
    exact he ▸ block28 j m
  by_cases h29 : k/32=29
  · have he : k=928+j.val := by dsimp [j]; omega
    exact he ▸ block29 j m
  by_cases h30 : k/32=30
  · have he : k=960+j.val := by dsimp [j]; omega
    exact he ▸ block30 j m
  by_cases h31 : k/32=31
  · have he : k=992+j.val := by dsimp [j]; omega
    exact he ▸ block31 j m
  have he : k=1024 := by omega
  exact he ▸ lastRow m

def fieldValue (s : Array ℤ) (i j : ℕ) (m : Bool) : ℤ :=
  let sh := s[j]?.getD 0
  let val := digit (index edges i sh) m
  if sh<0 ∧ m=false then -val else val

theorem fieldValue_correct (s : Array ℤ) (i j : ℕ) (m : Bool) :
    fieldValue s i j m = lookup directionTable s i j (if m then 49 else 48) := by
  let sh := s[j]?.getD 0
  let n := index edges i sh
  have hn : n<1025 := index_bound ..
  have he : directionTable[n]?.getD 0=packedRow n := by simp [directionTable,hn]
  change (if sh<0 ∧ m=false then -(digit n m) else digit n m)=_
  rw [digit_correct _ hn]
  unfold lookup
  change _ = if sh<0 then -((-1)^(if m then 49 else 48:ℕ)*getDigit radix bias (directionTable[n]?.getD 0) _)
    else getDigit radix bias (directionTable[n]?.getD 0) _
  rw [he]
  cases m <;> by_cases hh : sh<0 <;> norm_num [hh]

end Grothendieck.Harmonic.Leading
