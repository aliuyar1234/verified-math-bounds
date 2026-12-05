import Grothendieck.LayerAssembly
import Grothendieck.LayerData.Row22P00
import Grothendieck.LayerData.Row22P01
import Grothendieck.LayerData.Row22P02
import Grothendieck.LayerData.Row22P03
import Grothendieck.LayerData.Row22P04
import Grothendieck.LayerData.Row22P05
import Grothendieck.LayerData.Row22P06
import Grothendieck.LayerData.Row22P07
import Grothendieck.LayerData.Row22P08
import Grothendieck.LayerData.Row22P09
import Grothendieck.LayerData.Row22P10
import Grothendieck.LayerData.Row22P11
import Grothendieck.LayerData.Row22P12
import Grothendieck.LayerData.Row22P13
import Grothendieck.LayerData.Row22P14
import Grothendieck.LayerData.Row22P15
import Grothendieck.LayerData.Row22P16
import Grothendieck.LayerData.Row22P17
import Grothendieck.LayerData.Row22P18
import Grothendieck.LayerData.Row22P19
import Grothendieck.LayerData.Row22P20
import Grothendieck.LayerData.Row22P21
import Grothendieck.LayerData.Row22P22
import Grothendieck.LayerData.Row22P23
import Grothendieck.LayerData.Row22P24
import Grothendieck.LayerData.Row22P25
import Grothendieck.LayerData.Row22P26
import Grothendieck.LayerData.Row22P27
import Grothendieck.LayerData.Row22P28
import Grothendieck.LayerData.Row22P29
import Grothendieck.LayerData.Row22P30
import Grothendieck.LayerData.Row22P31
import Grothendieck.LayerData.Row22P32
import Grothendieck.LayerData.Row22P33
import Grothendieck.LayerData.Row22P34
import Grothendieck.LayerData.Row22P35
import Grothendieck.LayerData.Row22P36
import Grothendieck.LayerData.Row22P37
import Grothendieck.LayerData.Row22P38

namespace Grothendieck.Harmonic.Data

noncomputable def layerChunks22 : Array (Array ℤ) :=
  #[layers22p00.words, layers22p01.words, layers22p02.words, layers22p03.words, layers22p04.words, layers22p05.words, layers22p06.words, layers22p07.words, layers22p08.words, layers22p09.words, layers22p10.words, layers22p11.words, layers22p12.words, layers22p13.words, layers22p14.words, layers22p15.words, layers22p16.words, layers22p17.words, layers22p18.words, layers22p19.words, layers22p20.words, layers22p21.words, layers22p22.words, layers22p23.words, layers22p24.words, layers22p25.words, layers22p26.words, layers22p27.words, layers22p28.words, layers22p29.words, layers22p30.words, layers22p31.words, layers22p32.words, layers22p33.words, layers22p34.words, layers22p35.words, layers22p36.words, layers22p37.words, layers22p38.words]

private theorem layers22_check00 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 0 16 :=
  layerBlock_checks (b := 0) layers22p00 (by decide) layerChunks22 rfl

private theorem layers22_check01 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 16 16 :=
  layerBlock_checks (b := 1) layers22p01 (by decide) layerChunks22 rfl

private theorem layers22_check02 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 32 16 :=
  layerBlock_checks (b := 2) layers22p02 (by decide) layerChunks22 rfl

private theorem layers22_check03 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 48 16 :=
  layerBlock_checks (b := 3) layers22p03 (by decide) layerChunks22 rfl

private theorem layers22_check04 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 64 16 :=
  layerBlock_checks (b := 4) layers22p04 (by decide) layerChunks22 rfl

private theorem layers22_check05 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 80 16 :=
  layerBlock_checks (b := 5) layers22p05 (by decide) layerChunks22 rfl

private theorem layers22_check06 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 96 16 :=
  layerBlock_checks (b := 6) layers22p06 (by decide) layerChunks22 rfl

private theorem layers22_check07 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 112 16 :=
  layerBlock_checks (b := 7) layers22p07 (by decide) layerChunks22 rfl

private theorem layers22_check08 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 128 16 :=
  layerBlock_checks (b := 8) layers22p08 (by decide) layerChunks22 rfl

private theorem layers22_check09 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 144 16 :=
  layerBlock_checks (b := 9) layers22p09 (by decide) layerChunks22 rfl

private theorem layers22_check10 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 160 16 :=
  layerBlock_checks (b := 10) layers22p10 (by decide) layerChunks22 rfl

private theorem layers22_check11 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 176 16 :=
  layerBlock_checks (b := 11) layers22p11 (by decide) layerChunks22 rfl

private theorem layers22_check12 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 192 16 :=
  layerBlock_checks (b := 12) layers22p12 (by decide) layerChunks22 rfl

private theorem layers22_check13 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 208 16 :=
  layerBlock_checks (b := 13) layers22p13 (by decide) layerChunks22 rfl

private theorem layers22_check14 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 224 16 :=
  layerBlock_checks (b := 14) layers22p14 (by decide) layerChunks22 rfl

private theorem layers22_check15 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 240 16 :=
  layerBlock_checks (b := 15) layers22p15 (by decide) layerChunks22 rfl

private theorem layers22_check16 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 256 16 :=
  layerBlock_checks (b := 16) layers22p16 (by decide) layerChunks22 rfl

private theorem layers22_check17 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 272 16 :=
  layerBlock_checks (b := 17) layers22p17 (by decide) layerChunks22 rfl

private theorem layers22_check18 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 288 16 :=
  layerBlock_checks (b := 18) layers22p18 (by decide) layerChunks22 rfl

private theorem layers22_check19 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 304 16 :=
  layerBlock_checks (b := 19) layers22p19 (by decide) layerChunks22 rfl

private theorem layers22_check20 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 320 16 :=
  layerBlock_checks (b := 20) layers22p20 (by decide) layerChunks22 rfl

private theorem layers22_check21 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 336 16 :=
  layerBlock_checks (b := 21) layers22p21 (by decide) layerChunks22 rfl

private theorem layers22_check22 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 352 16 :=
  layerBlock_checks (b := 22) layers22p22 (by decide) layerChunks22 rfl

private theorem layers22_check23 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 368 16 :=
  layerBlock_checks (b := 23) layers22p23 (by decide) layerChunks22 rfl

private theorem layers22_check24 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 384 16 :=
  layerBlock_checks (b := 24) layers22p24 (by decide) layerChunks22 rfl

private theorem layers22_check25 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 400 16 :=
  layerBlock_checks (b := 25) layers22p25 (by decide) layerChunks22 rfl

private theorem layers22_check26 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 416 16 :=
  layerBlock_checks (b := 26) layers22p26 (by decide) layerChunks22 rfl

private theorem layers22_check27 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 432 16 :=
  layerBlock_checks (b := 27) layers22p27 (by decide) layerChunks22 rfl

private theorem layers22_check28 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 448 16 :=
  layerBlock_checks (b := 28) layers22p28 (by decide) layerChunks22 rfl

private theorem layers22_check29 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 464 16 :=
  layerBlock_checks (b := 29) layers22p29 (by decide) layerChunks22 rfl

private theorem layers22_check30 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 480 16 :=
  layerBlock_checks (b := 30) layers22p30 (by decide) layerChunks22 rfl

private theorem layers22_check31 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 496 16 :=
  layerBlock_checks (b := 31) layers22p31 (by decide) layerChunks22 rfl

private theorem layers22_check32 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 512 16 :=
  layerBlock_checks (b := 32) layers22p32 (by decide) layerChunks22 rfl

private theorem layers22_check33 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 528 16 :=
  layerBlock_checks (b := 33) layers22p33 (by decide) layerChunks22 rfl

private theorem layers22_check34 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 544 16 :=
  layerBlock_checks (b := 34) layers22p34 (by decide) layerChunks22 rfl

private theorem layers22_check35 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 560 16 :=
  layerBlock_checks (b := 35) layers22p35 (by decide) layerChunks22 rfl

private theorem layers22_check36 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 576 16 :=
  layerBlock_checks (b := 36) layers22p36 (by decide) layerChunks22 rfl

private theorem layers22_check37 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 592 16 :=
  layerBlock_checks (b := 37) layers22p37 (by decide) layerChunks22 rfl

private theorem layers22_check38 : Checks (fun j => fetchLayer layerChunks22 j = layerWord strongCov energy22 610 j) 608 2 :=
  layerBlock_checks (b := 38) layers22p38 (by decide) layerChunks22 rfl

noncomputable def layerBank22 : LayerBank strongCov energy22 610 :=
  ⟨fetchLayer layerChunks22, fun j hj => by
    have checked : Checks (fun i => fetchLayer layerChunks22 i = layerWord strongCov energy22 610 i) 0 610 := (Checks.append layers22_check00 (Checks.append layers22_check01 (Checks.append layers22_check02 (Checks.append layers22_check03 (Checks.append layers22_check04 (Checks.append layers22_check05 (Checks.append layers22_check06 (Checks.append layers22_check07 (Checks.append layers22_check08 (Checks.append layers22_check09 (Checks.append layers22_check10 (Checks.append layers22_check11 (Checks.append layers22_check12 (Checks.append layers22_check13 (Checks.append layers22_check14 (Checks.append layers22_check15 (Checks.append layers22_check16 (Checks.append layers22_check17 (Checks.append layers22_check18 (Checks.append layers22_check19 (Checks.append layers22_check20 (Checks.append layers22_check21 (Checks.append layers22_check22 (Checks.append layers22_check23 (Checks.append layers22_check24 (Checks.append layers22_check25 (Checks.append layers22_check26 (Checks.append layers22_check27 (Checks.append layers22_check28 (Checks.append layers22_check29 (Checks.append layers22_check30 (Checks.append layers22_check31 (Checks.append layers22_check32 (Checks.append layers22_check33 (Checks.append layers22_check34 (Checks.append layers22_check35 (Checks.append layers22_check36 (Checks.append layers22_check37 layers22_check38))))))))))))))))))))))))))))))))))))))
    simpa only [Nat.zero_add] using checked ⟨j,hj⟩⟩

end Grothendieck.Harmonic.Data
