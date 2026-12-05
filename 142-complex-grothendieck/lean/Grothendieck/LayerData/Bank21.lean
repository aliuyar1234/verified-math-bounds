import Grothendieck.LayerAssembly
import Grothendieck.LayerData.Row21P00
import Grothendieck.LayerData.Row21P01
import Grothendieck.LayerData.Row21P02
import Grothendieck.LayerData.Row21P03
import Grothendieck.LayerData.Row21P04
import Grothendieck.LayerData.Row21P05
import Grothendieck.LayerData.Row21P06
import Grothendieck.LayerData.Row21P07
import Grothendieck.LayerData.Row21P08
import Grothendieck.LayerData.Row21P09
import Grothendieck.LayerData.Row21P10
import Grothendieck.LayerData.Row21P11
import Grothendieck.LayerData.Row21P12
import Grothendieck.LayerData.Row21P13
import Grothendieck.LayerData.Row21P14
import Grothendieck.LayerData.Row21P15
import Grothendieck.LayerData.Row21P16
import Grothendieck.LayerData.Row21P17
import Grothendieck.LayerData.Row21P18
import Grothendieck.LayerData.Row21P19
import Grothendieck.LayerData.Row21P20
import Grothendieck.LayerData.Row21P21
import Grothendieck.LayerData.Row21P22
import Grothendieck.LayerData.Row21P23
import Grothendieck.LayerData.Row21P24
import Grothendieck.LayerData.Row21P25
import Grothendieck.LayerData.Row21P26
import Grothendieck.LayerData.Row21P27
import Grothendieck.LayerData.Row21P28
import Grothendieck.LayerData.Row21P29
import Grothendieck.LayerData.Row21P30
import Grothendieck.LayerData.Row21P31
import Grothendieck.LayerData.Row21P32
import Grothendieck.LayerData.Row21P33
import Grothendieck.LayerData.Row21P34
import Grothendieck.LayerData.Row21P35
import Grothendieck.LayerData.Row21P36
import Grothendieck.LayerData.Row21P37
import Grothendieck.LayerData.Row21P38

namespace Grothendieck.Harmonic.Data

noncomputable def layerChunks21 : Array (Array ℤ) :=
  #[layers21p00.words, layers21p01.words, layers21p02.words, layers21p03.words, layers21p04.words, layers21p05.words, layers21p06.words, layers21p07.words, layers21p08.words, layers21p09.words, layers21p10.words, layers21p11.words, layers21p12.words, layers21p13.words, layers21p14.words, layers21p15.words, layers21p16.words, layers21p17.words, layers21p18.words, layers21p19.words, layers21p20.words, layers21p21.words, layers21p22.words, layers21p23.words, layers21p24.words, layers21p25.words, layers21p26.words, layers21p27.words, layers21p28.words, layers21p29.words, layers21p30.words, layers21p31.words, layers21p32.words, layers21p33.words, layers21p34.words, layers21p35.words, layers21p36.words, layers21p37.words, layers21p38.words]

private theorem layers21_check00 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 0 16 :=
  layerBlock_checks (b := 0) layers21p00 (by decide) layerChunks21 rfl

private theorem layers21_check01 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 16 16 :=
  layerBlock_checks (b := 1) layers21p01 (by decide) layerChunks21 rfl

private theorem layers21_check02 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 32 16 :=
  layerBlock_checks (b := 2) layers21p02 (by decide) layerChunks21 rfl

private theorem layers21_check03 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 48 16 :=
  layerBlock_checks (b := 3) layers21p03 (by decide) layerChunks21 rfl

private theorem layers21_check04 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 64 16 :=
  layerBlock_checks (b := 4) layers21p04 (by decide) layerChunks21 rfl

private theorem layers21_check05 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 80 16 :=
  layerBlock_checks (b := 5) layers21p05 (by decide) layerChunks21 rfl

private theorem layers21_check06 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 96 16 :=
  layerBlock_checks (b := 6) layers21p06 (by decide) layerChunks21 rfl

private theorem layers21_check07 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 112 16 :=
  layerBlock_checks (b := 7) layers21p07 (by decide) layerChunks21 rfl

private theorem layers21_check08 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 128 16 :=
  layerBlock_checks (b := 8) layers21p08 (by decide) layerChunks21 rfl

private theorem layers21_check09 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 144 16 :=
  layerBlock_checks (b := 9) layers21p09 (by decide) layerChunks21 rfl

private theorem layers21_check10 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 160 16 :=
  layerBlock_checks (b := 10) layers21p10 (by decide) layerChunks21 rfl

private theorem layers21_check11 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 176 16 :=
  layerBlock_checks (b := 11) layers21p11 (by decide) layerChunks21 rfl

private theorem layers21_check12 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 192 16 :=
  layerBlock_checks (b := 12) layers21p12 (by decide) layerChunks21 rfl

private theorem layers21_check13 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 208 16 :=
  layerBlock_checks (b := 13) layers21p13 (by decide) layerChunks21 rfl

private theorem layers21_check14 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 224 16 :=
  layerBlock_checks (b := 14) layers21p14 (by decide) layerChunks21 rfl

private theorem layers21_check15 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 240 16 :=
  layerBlock_checks (b := 15) layers21p15 (by decide) layerChunks21 rfl

private theorem layers21_check16 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 256 16 :=
  layerBlock_checks (b := 16) layers21p16 (by decide) layerChunks21 rfl

private theorem layers21_check17 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 272 16 :=
  layerBlock_checks (b := 17) layers21p17 (by decide) layerChunks21 rfl

private theorem layers21_check18 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 288 16 :=
  layerBlock_checks (b := 18) layers21p18 (by decide) layerChunks21 rfl

private theorem layers21_check19 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 304 16 :=
  layerBlock_checks (b := 19) layers21p19 (by decide) layerChunks21 rfl

private theorem layers21_check20 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 320 16 :=
  layerBlock_checks (b := 20) layers21p20 (by decide) layerChunks21 rfl

private theorem layers21_check21 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 336 16 :=
  layerBlock_checks (b := 21) layers21p21 (by decide) layerChunks21 rfl

private theorem layers21_check22 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 352 16 :=
  layerBlock_checks (b := 22) layers21p22 (by decide) layerChunks21 rfl

private theorem layers21_check23 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 368 16 :=
  layerBlock_checks (b := 23) layers21p23 (by decide) layerChunks21 rfl

private theorem layers21_check24 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 384 16 :=
  layerBlock_checks (b := 24) layers21p24 (by decide) layerChunks21 rfl

private theorem layers21_check25 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 400 16 :=
  layerBlock_checks (b := 25) layers21p25 (by decide) layerChunks21 rfl

private theorem layers21_check26 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 416 16 :=
  layerBlock_checks (b := 26) layers21p26 (by decide) layerChunks21 rfl

private theorem layers21_check27 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 432 16 :=
  layerBlock_checks (b := 27) layers21p27 (by decide) layerChunks21 rfl

private theorem layers21_check28 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 448 16 :=
  layerBlock_checks (b := 28) layers21p28 (by decide) layerChunks21 rfl

private theorem layers21_check29 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 464 16 :=
  layerBlock_checks (b := 29) layers21p29 (by decide) layerChunks21 rfl

private theorem layers21_check30 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 480 16 :=
  layerBlock_checks (b := 30) layers21p30 (by decide) layerChunks21 rfl

private theorem layers21_check31 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 496 16 :=
  layerBlock_checks (b := 31) layers21p31 (by decide) layerChunks21 rfl

private theorem layers21_check32 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 512 16 :=
  layerBlock_checks (b := 32) layers21p32 (by decide) layerChunks21 rfl

private theorem layers21_check33 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 528 16 :=
  layerBlock_checks (b := 33) layers21p33 (by decide) layerChunks21 rfl

private theorem layers21_check34 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 544 16 :=
  layerBlock_checks (b := 34) layers21p34 (by decide) layerChunks21 rfl

private theorem layers21_check35 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 560 16 :=
  layerBlock_checks (b := 35) layers21p35 (by decide) layerChunks21 rfl

private theorem layers21_check36 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 576 16 :=
  layerBlock_checks (b := 36) layers21p36 (by decide) layerChunks21 rfl

private theorem layers21_check37 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 592 16 :=
  layerBlock_checks (b := 37) layers21p37 (by decide) layerChunks21 rfl

private theorem layers21_check38 : Checks (fun j => fetchLayer layerChunks21 j = layerWord strongCov energy21 610 j) 608 2 :=
  layerBlock_checks (b := 38) layers21p38 (by decide) layerChunks21 rfl

noncomputable def layerBank21 : LayerBank strongCov energy21 610 :=
  ⟨fetchLayer layerChunks21, fun j hj => by
    have checked : Checks (fun i => fetchLayer layerChunks21 i = layerWord strongCov energy21 610 i) 0 610 := (Checks.append layers21_check00 (Checks.append layers21_check01 (Checks.append layers21_check02 (Checks.append layers21_check03 (Checks.append layers21_check04 (Checks.append layers21_check05 (Checks.append layers21_check06 (Checks.append layers21_check07 (Checks.append layers21_check08 (Checks.append layers21_check09 (Checks.append layers21_check10 (Checks.append layers21_check11 (Checks.append layers21_check12 (Checks.append layers21_check13 (Checks.append layers21_check14 (Checks.append layers21_check15 (Checks.append layers21_check16 (Checks.append layers21_check17 (Checks.append layers21_check18 (Checks.append layers21_check19 (Checks.append layers21_check20 (Checks.append layers21_check21 (Checks.append layers21_check22 (Checks.append layers21_check23 (Checks.append layers21_check24 (Checks.append layers21_check25 (Checks.append layers21_check26 (Checks.append layers21_check27 (Checks.append layers21_check28 (Checks.append layers21_check29 (Checks.append layers21_check30 (Checks.append layers21_check31 (Checks.append layers21_check32 (Checks.append layers21_check33 (Checks.append layers21_check34 (Checks.append layers21_check35 (Checks.append layers21_check36 (Checks.append layers21_check37 layers21_check38))))))))))))))))))))))))))))))))))))))
    simpa only [Nat.zero_add] using checked ⟨j,hj⟩⟩

end Grothendieck.Harmonic.Data
