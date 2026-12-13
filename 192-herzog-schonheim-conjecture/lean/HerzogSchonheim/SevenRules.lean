module

public import HerzogSchonheim.SevenAtlas
public import HerzogSchonheim.SevenLimits
public import HerzogSchonheim.SevenPair7x9x12
public import HerzogSchonheim.SevenPair7x8x12
public import HerzogSchonheim.SevenPair7x8x36
public import HerzogSchonheim.SevenPair7x12x18
public import HerzogSchonheim.SevenPair5x12x18
public import HerzogSchonheim.SevenPair7x18x24
public import HerzogSchonheim.SevenPair5x6x9
public import HerzogSchonheim.SevenPair7x6x9
public import HerzogSchonheim.SevenPair5x24x36
public import HerzogSchonheim.SevenPair7x24x36
public import HerzogSchonheim.SevenBlock7x10x8x18
public import HerzogSchonheim.SevenBlock7x10x8x9
public import HerzogSchonheim.SevenBlock7x18x10x12
public import HerzogSchonheim.SevenBlock5x9x12x8
public import HerzogSchonheim.SevenBlock7x8x6x5
public import HerzogSchonheim.SevenBlock7x8x10x6
public import HerzogSchonheim.SevenBlock7x6x10x8
public import HerzogSchonheim.SevenBlock5x21x12x8
public import HerzogSchonheim.SevenMeet7x10x8x6
public import HerzogSchonheim.SevenMeet7x8x6x9
public import HerzogSchonheim.SevenMeet7x10x6x9
public import HerzogSchonheim.SevenMeet7x10x8x12
public import HerzogSchonheim.SevenMeet7x10x12x9
public import HerzogSchonheim.SevenLink7x8x10x12
public import HerzogSchonheim.SevenLink7x8x10x18
public import HerzogSchonheim.SevenLink7x9x10x8
public import HerzogSchonheim.SevenLink7x8x10x9

/-! # Intersection rules for the final counting argument -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7.Costs

variable {F : Family}

set_option maxHeartbeats 2400000

theorem duo7x9x12 (ha : Size F 9) (hb : Size F 12) (hl : Down F 9 12 3) :
    Ban F 7 [9,12] 1 :=
  ban_two ha hb (separate (.inr rfl) seven_order shifted7 covers9 covers12 apart7x9x12 ha hb hl)
    (by decide)

theorem duo7x8x12 (ha : Size F 8) (hb : Size F 12) (hl : Down F 8 12 4) :
    Ban F 7 [8,12] 1 :=
  ban_two ha hb (separate (.inr rfl) seven_order shifted7 covers8 covers12 apart7x8x12 ha hb hl)
    (by decide)

theorem duo7x8x36 (ha : Size F 8) (hb : Size F 36) (hl : Down F 8 36 4) :
    Ban F 7 [8,36] 1 :=
  ban_two ha hb (separate (.inr rfl) seven_order shifted7 covers8 covers36 apart7x8x36 ha hb hl)
    (by decide)

theorem duo7x12x18 (ha : Size F 18) (hb : Size F 12) (hl : Down F 18 12 3) :
    Ban F 7 [18,12] 1 :=
  ban_two ha hb (separate (.inr rfl) seven_order shifted7 covers18 covers12 apart7x12x18 ha hb hl)
    (by decide)

theorem duo5x12x18 (ha : Size F 18) (hb : Size F 12) (hl : Down F 18 12 6) :
    Ban F 5 [18,12] 1 :=
  ban_two ha hb (separate (.inl rfl) five_order shifted5 covers18 covers12 apart5x12x18 ha hb hl)
    (by decide)

theorem duo7x18x24 (ha : Size F 18) (hb : Size F 24) (hl : Down F 18 24 6) :
    Ban F 7 [18,24] 1 :=
  ban_two ha hb (separate (.inr rfl) seven_order shifted7 covers18 covers24 apart7x18x24 ha hb hl)
    (by decide)

theorem duo5x6x9 (ha : Size F 6) (hb : Size F 9) (hl : Down F 6 9 3) :
    Ban F 5 [6,9] 1 :=
  ban_two ha hb (separate (.inl rfl) five_order shifted5 covers6 covers9 apart5x6x9 ha hb hl)
    (by decide)

theorem duo7x6x9 (ha : Size F 6) (hb : Size F 9) (hl : Down F 6 9 3) :
    Ban F 7 [6,9] 1 :=
  ban_two ha hb (separate (.inr rfl) seven_order shifted7 covers6 covers9 apart7x6x9 ha hb hl)
    (by decide)

theorem duo5x24x36 (ha : Size F 36) (hb : Size F 24) (hl : Down F 36 24 12) :
    Ban F 5 [36,24] 1 :=
  ban_two ha hb (separate (.inl rfl) five_order shifted5 covers36 covers24 apart5x24x36 ha hb hl)
    (by decide)

theorem duo7x24x36 (ha : Size F 36) (hb : Size F 24) (hl : Down F 36 24 12) :
    Ban F 7 [36,24] 1 :=
  ban_two ha hb (separate (.inr rfl) seven_order shifted7 covers36 covers24 apart7x24x36 ha hb hl)
    (by decide)

theorem deny7x10x8x18 (s10 : Size F 10) (s8 : Size F 8) (s18 : Size F 18)
    (e0 : Down F 10 8 2) (e1 : Down F 10 18 1) (e2 : Down F 8 18 1) :
    Ban F 7 [10,8,18] 2 :=
  ban_three s10 s8 s18 (excluded (.inr rfl) seven_order shifted7 covers10 covers8 covers18
    block7x10x8x18 s10 s8 s18 e0 e1 e2) (by decide)

theorem deny7x10x8x9 (s10 : Size F 10) (s8 : Size F 8) (s9 : Size F 9)
    (e0 : Down F 10 8 2) (e1 : Down F 10 9 1) (e2 : Down F 8 9 1) :
    Ban F 7 [10,8,9] 2 :=
  ban_three s10 s8 s9 (excluded (.inr rfl) seven_order shifted7 covers10 covers8 covers9
    block7x10x8x9 s10 s8 s9 e0 e1 e2) (by decide)

theorem deny7x18x10x12 (s18 : Size F 18) (s10 : Size F 10) (s12 : Size F 12)
    (e0 : Down F 18 10 2) (e1 : Down F 18 12 2) (e2 : Down F 10 12 2) :
    Ban F 7 [18,10,12] 2 :=
  ban_three s18 s10 s12 (excluded (.inr rfl) seven_order shifted7 covers18 covers10 covers12
    block7x18x10x12 s18 s10 s12 e0 e1 e2) (by decide)

theorem deny5x9x12x8 (s9 : Size F 9) (s12 : Size F 12) (s8 : Size F 8)
    (e0 : Down F 9 12 3) (e1 : Down F 9 8 0) (e2 : Down F 12 8 4) :
    Ban F 5 [9,12,8] 2 :=
  ban_three s9 s12 s8 (excluded (.inl rfl) five_order shifted5 covers9 covers12 covers8
    block5x9x12x8 s9 s12 s8 e0 e1 e2) (by decide)

theorem deny7x8x6x5 (s8 : Size F 8) (s6 : Size F 6) (s5 : Size F 5)
    (e0 : Down F 8 6 2) (e1 : Down F 8 5 1) (e2 : Down F 6 5 1) :
    Ban F 7 [8,6,5] 2 :=
  ban_three s8 s6 s5 (excluded (.inr rfl) seven_order shifted7 covers8 covers6 covers5
    block7x8x6x5 s8 s6 s5 e0 e1 e2) (by decide)

theorem deny7x8x10x6 (s8 : Size F 8) (s10 : Size F 10) (s6 : Size F 6)
    (e0 : Down F 8 10 2) (e1 : Down F 8 6 2) (e2 : Down F 10 6 1) :
    Ban F 7 [8,10,6] 2 :=
  ban_three s8 s10 s6 (excluded (.inr rfl) seven_order shifted7 covers8 covers10 covers6
    block7x8x10x6 s8 s10 s6 e0 e1 e2) (by decide)

theorem deny7x6x10x8 (s6 : Size F 6) (s10 : Size F 10) (s8 : Size F 8)
    (e0 : Down F 6 10 2) (e1 : Down F 6 8 2) (e2 : Down F 10 8 1) :
    Ban F 7 [6,10,8] 2 :=
  ban_three s6 s10 s8 (excluded (.inr rfl) seven_order shifted7 covers6 covers10 covers8
    block7x6x10x8 s6 s10 s8 e0 e1 e2) (by decide)

theorem deny5x21x12x8 (s21 : Size F 21) (s12 : Size F 12) (s8 : Size F 8)
    (e0 : Down F 21 12 3) (e1 : Down F 21 8 0) (e2 : Down F 12 8 4) :
    Ban F 5 [21,12,8] 2 :=
  ban_three s21 s12 s8 (excluded (.inl rfl) five_order shifted5 covers21 covers12 covers8
    block5x21x12x8 s21 s12 s8 e0 e1 e2) (by decide)

theorem joint7x10x8x6 (s10 : Size F 10) (s8 : Size F 8) (s6 : Size F 6)
    (e0 : Down F 10 8 2) (e1 : Down F 10 6 1) (e2 : Down F 8 6 1) :
    Join F 7 10 8 6 :=
  pinned_common (.inr rfl) seven_order shifted7 covers10 covers8 covers6
    meet7x10x8x6 s10 s8 s6 e0 e1 e2

theorem joint7x8x6x9 (s8 : Size F 8) (s6 : Size F 6) (s9 : Size F 9)
    (e0 : Down F 8 6 2) (e1 : Down F 8 9 1) (e2 : Down F 6 9 1) :
    Join F 7 8 6 9 :=
  pinned_common (.inr rfl) seven_order shifted7 covers8 covers6 covers9
    meet7x8x6x9 s8 s6 s9 e0 e1 e2

theorem joint7x10x6x9 (s10 : Size F 10) (s6 : Size F 6) (s9 : Size F 9)
    (e0 : Down F 10 6 2) (e1 : Down F 10 9 1) (e2 : Down F 6 9 1) :
    Join F 7 10 6 9 :=
  pinned_common (.inr rfl) seven_order shifted7 covers10 covers6 covers9
    meet7x10x6x9 s10 s6 s9 e0 e1 e2

theorem joint7x10x8x12 (s10 : Size F 10) (s8 : Size F 8) (s12 : Size F 12)
    (e0 : Down F 10 8 2) (e1 : Down F 10 12 2) (e2 : Down F 8 12 2) :
    Join F 7 10 8 12 :=
  pinned_common (.inr rfl) seven_order shifted7 covers10 covers8 covers12
    meet7x10x8x12 s10 s8 s12 e0 e1 e2

theorem joint7x10x12x9 (s10 : Size F 10) (s12 : Size F 12) (s9 : Size F 9)
    (e0 : Down F 10 12 2) (e1 : Down F 10 9 1) (e2 : Down F 12 9 1) :
    Join F 7 10 12 9 :=
  pinned_common (.inr rfl) seven_order shifted7 covers10 covers12 covers9
    meet7x10x12x9 s10 s12 s9 e0 e1 e2

theorem linked7x8x10x12 (s8 : Size F 8) (s10 : Size F 10) (s12 : Size F 12) (s18 : Size F 18)
    (e0 : Down F 8 10 2) (e1 : Down F 8 12 2) (e2 : Down F 10 12 0)
    (e3 : Down F 8 18 2) (e4 : Down F 10 18 1) (e5 : Down F 12 18 6) :
    Join F 7 8 10 12 :=
  pinned_fourth (.inr rfl) seven_order shifted7 covers8 covers10 covers12 covers18
    link7x8x10x12 s8 s10 s12 s18 e0 e1 e2 (by decide) e3 e4 e5

theorem linked7x8x10x18 (s8 : Size F 8) (s10 : Size F 10) (s18 : Size F 18) (s12 : Size F 12)
    (e0 : Down F 8 10 2) (e1 : Down F 8 18 2) (e2 : Down F 10 18 0)
    (e3 : Down F 8 12 2) (e4 : Down F 10 12 1) (e5 : Down F 18 12 6) :
    Join F 7 8 10 18 :=
  pinned_fourth (.inr rfl) seven_order shifted7 covers8 covers10 covers18 covers12
    link7x8x10x18 s8 s10 s18 s12 e0 e1 e2 (by decide) e3 e4 e5

theorem linked7x9x10x8 (s9 : Size F 9) (s10 : Size F 10) (s8 : Size F 8) (s12 : Size F 12)
    (e0 : Down F 9 10 1) (e1 : Down F 9 8 1) (e2 : Down F 10 8 1)
    (e3 : Down F 9 12 3) (e4 : Down F 10 12 2) (e5 : Down F 8 12 4) :
    Join F 7 9 10 8 :=
  pinned_fourth (.inr rfl) seven_order shifted7 covers9 covers10 covers8 covers12
    link7x9x10x8 s9 s10 s8 s12 e0 e1 e2 (by decide) e3 e4 e5

theorem linked7x8x10x9 (s8 : Size F 8) (s10 : Size F 10) (s9 : Size F 9) (s12 : Size F 12)
    (e0 : Down F 8 10 2) (e1 : Down F 8 9 1) (e2 : Down F 10 9 0)
    (e3 : Down F 8 12 4) (e4 : Down F 10 12 2) (e5 : Down F 9 12 3) :
    Join F 7 8 10 9 :=
  pinned_fourth (.inr rfl) seven_order shifted7 covers8 covers10 covers9 covers12
    link7x8x10x9 s8 s10 s9 s12 e0 e1 e2 (by decide) e3 e4 e5


end HerzogSchonheim.Exponents.Alt7.Costs
