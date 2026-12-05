import Grothendieck.LayerAssembly
import Grothendieck.LayerData.Row26P00
import Grothendieck.LayerData.Row26P01
import Grothendieck.LayerData.Row26P02
import Grothendieck.LayerData.Row26P03
import Grothendieck.LayerData.Row26P04
import Grothendieck.LayerData.Row26P05
import Grothendieck.LayerData.Row26P06
import Grothendieck.LayerData.Row26P07
import Grothendieck.LayerData.Row26P08
import Grothendieck.LayerData.Row26P09
import Grothendieck.LayerData.Row26P10
import Grothendieck.LayerData.Row26P11
import Grothendieck.LayerData.Row26P12
import Grothendieck.LayerData.Row26P13
import Grothendieck.LayerData.Row26P14
import Grothendieck.LayerData.Row26P15
import Grothendieck.LayerData.Row26P16
import Grothendieck.LayerData.Row26P17
import Grothendieck.LayerData.Row26P18
import Grothendieck.LayerData.Row26P19
import Grothendieck.LayerData.Row26P20
import Grothendieck.LayerData.Row26P21
import Grothendieck.LayerData.Row26P22
import Grothendieck.LayerData.Row26P23
import Grothendieck.LayerData.Row26P24
import Grothendieck.LayerData.Row26P25
import Grothendieck.LayerData.Row26P26
import Grothendieck.LayerData.Row26P27
import Grothendieck.LayerData.Row26P28
import Grothendieck.LayerData.Row26P29
import Grothendieck.LayerData.Row26P30
import Grothendieck.LayerData.Row26P31
import Grothendieck.LayerData.Row26P32
import Grothendieck.LayerData.Row26P33
import Grothendieck.LayerData.Row26P34
import Grothendieck.LayerData.Row26P35
import Grothendieck.LayerData.Row26P36
import Grothendieck.LayerData.Row26P37
import Grothendieck.LayerData.Row26P38

namespace Grothendieck.Harmonic.Data

noncomputable def layerChunks26 : Array (Array ℤ) :=
  #[layers26p00.words, layers26p01.words, layers26p02.words, layers26p03.words, layers26p04.words, layers26p05.words, layers26p06.words, layers26p07.words, layers26p08.words, layers26p09.words, layers26p10.words, layers26p11.words, layers26p12.words, layers26p13.words, layers26p14.words, layers26p15.words, layers26p16.words, layers26p17.words, layers26p18.words, layers26p19.words, layers26p20.words, layers26p21.words, layers26p22.words, layers26p23.words, layers26p24.words, layers26p25.words, layers26p26.words, layers26p27.words, layers26p28.words, layers26p29.words, layers26p30.words, layers26p31.words, layers26p32.words, layers26p33.words, layers26p34.words, layers26p35.words, layers26p36.words, layers26p37.words, layers26p38.words]

private theorem layers26_check00 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 0 16 :=
  layerBlock_checks (b := 0) layers26p00 (by decide) layerChunks26 rfl

private theorem layers26_check01 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 16 16 :=
  layerBlock_checks (b := 1) layers26p01 (by decide) layerChunks26 rfl

private theorem layers26_check02 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 32 16 :=
  layerBlock_checks (b := 2) layers26p02 (by decide) layerChunks26 rfl

private theorem layers26_check03 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 48 16 :=
  layerBlock_checks (b := 3) layers26p03 (by decide) layerChunks26 rfl

private theorem layers26_check04 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 64 16 :=
  layerBlock_checks (b := 4) layers26p04 (by decide) layerChunks26 rfl

private theorem layers26_check05 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 80 16 :=
  layerBlock_checks (b := 5) layers26p05 (by decide) layerChunks26 rfl

private theorem layers26_check06 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 96 16 :=
  layerBlock_checks (b := 6) layers26p06 (by decide) layerChunks26 rfl

private theorem layers26_check07 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 112 16 :=
  layerBlock_checks (b := 7) layers26p07 (by decide) layerChunks26 rfl

private theorem layers26_check08 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 128 16 :=
  layerBlock_checks (b := 8) layers26p08 (by decide) layerChunks26 rfl

private theorem layers26_check09 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 144 16 :=
  layerBlock_checks (b := 9) layers26p09 (by decide) layerChunks26 rfl

private theorem layers26_check10 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 160 16 :=
  layerBlock_checks (b := 10) layers26p10 (by decide) layerChunks26 rfl

private theorem layers26_check11 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 176 16 :=
  layerBlock_checks (b := 11) layers26p11 (by decide) layerChunks26 rfl

private theorem layers26_check12 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 192 16 :=
  layerBlock_checks (b := 12) layers26p12 (by decide) layerChunks26 rfl

private theorem layers26_check13 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 208 16 :=
  layerBlock_checks (b := 13) layers26p13 (by decide) layerChunks26 rfl

private theorem layers26_check14 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 224 16 :=
  layerBlock_checks (b := 14) layers26p14 (by decide) layerChunks26 rfl

private theorem layers26_check15 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 240 16 :=
  layerBlock_checks (b := 15) layers26p15 (by decide) layerChunks26 rfl

private theorem layers26_check16 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 256 16 :=
  layerBlock_checks (b := 16) layers26p16 (by decide) layerChunks26 rfl

private theorem layers26_check17 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 272 16 :=
  layerBlock_checks (b := 17) layers26p17 (by decide) layerChunks26 rfl

private theorem layers26_check18 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 288 16 :=
  layerBlock_checks (b := 18) layers26p18 (by decide) layerChunks26 rfl

private theorem layers26_check19 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 304 16 :=
  layerBlock_checks (b := 19) layers26p19 (by decide) layerChunks26 rfl

private theorem layers26_check20 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 320 16 :=
  layerBlock_checks (b := 20) layers26p20 (by decide) layerChunks26 rfl

private theorem layers26_check21 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 336 16 :=
  layerBlock_checks (b := 21) layers26p21 (by decide) layerChunks26 rfl

private theorem layers26_check22 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 352 16 :=
  layerBlock_checks (b := 22) layers26p22 (by decide) layerChunks26 rfl

private theorem layers26_check23 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 368 16 :=
  layerBlock_checks (b := 23) layers26p23 (by decide) layerChunks26 rfl

private theorem layers26_check24 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 384 16 :=
  layerBlock_checks (b := 24) layers26p24 (by decide) layerChunks26 rfl

private theorem layers26_check25 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 400 16 :=
  layerBlock_checks (b := 25) layers26p25 (by decide) layerChunks26 rfl

private theorem layers26_check26 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 416 16 :=
  layerBlock_checks (b := 26) layers26p26 (by decide) layerChunks26 rfl

private theorem layers26_check27 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 432 16 :=
  layerBlock_checks (b := 27) layers26p27 (by decide) layerChunks26 rfl

private theorem layers26_check28 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 448 16 :=
  layerBlock_checks (b := 28) layers26p28 (by decide) layerChunks26 rfl

private theorem layers26_check29 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 464 16 :=
  layerBlock_checks (b := 29) layers26p29 (by decide) layerChunks26 rfl

private theorem layers26_check30 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 480 16 :=
  layerBlock_checks (b := 30) layers26p30 (by decide) layerChunks26 rfl

private theorem layers26_check31 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 496 16 :=
  layerBlock_checks (b := 31) layers26p31 (by decide) layerChunks26 rfl

private theorem layers26_check32 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 512 16 :=
  layerBlock_checks (b := 32) layers26p32 (by decide) layerChunks26 rfl

private theorem layers26_check33 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 528 16 :=
  layerBlock_checks (b := 33) layers26p33 (by decide) layerChunks26 rfl

private theorem layers26_check34 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 544 16 :=
  layerBlock_checks (b := 34) layers26p34 (by decide) layerChunks26 rfl

private theorem layers26_check35 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 560 16 :=
  layerBlock_checks (b := 35) layers26p35 (by decide) layerChunks26 rfl

private theorem layers26_check36 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 576 16 :=
  layerBlock_checks (b := 36) layers26p36 (by decide) layerChunks26 rfl

private theorem layers26_check37 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 592 16 :=
  layerBlock_checks (b := 37) layers26p37 (by decide) layerChunks26 rfl

private theorem layers26_check38 : Checks (fun j => fetchLayer layerChunks26 j = layerWord strongCov energy26 610 j) 608 2 :=
  layerBlock_checks (b := 38) layers26p38 (by decide) layerChunks26 rfl

noncomputable def layerBank26 : LayerBank strongCov energy26 610 :=
  ⟨fetchLayer layerChunks26, fun j hj => by
    have checked : Checks (fun i => fetchLayer layerChunks26 i = layerWord strongCov energy26 610 i) 0 610 := (Checks.append layers26_check00 (Checks.append layers26_check01 (Checks.append layers26_check02 (Checks.append layers26_check03 (Checks.append layers26_check04 (Checks.append layers26_check05 (Checks.append layers26_check06 (Checks.append layers26_check07 (Checks.append layers26_check08 (Checks.append layers26_check09 (Checks.append layers26_check10 (Checks.append layers26_check11 (Checks.append layers26_check12 (Checks.append layers26_check13 (Checks.append layers26_check14 (Checks.append layers26_check15 (Checks.append layers26_check16 (Checks.append layers26_check17 (Checks.append layers26_check18 (Checks.append layers26_check19 (Checks.append layers26_check20 (Checks.append layers26_check21 (Checks.append layers26_check22 (Checks.append layers26_check23 (Checks.append layers26_check24 (Checks.append layers26_check25 (Checks.append layers26_check26 (Checks.append layers26_check27 (Checks.append layers26_check28 (Checks.append layers26_check29 (Checks.append layers26_check30 (Checks.append layers26_check31 (Checks.append layers26_check32 (Checks.append layers26_check33 (Checks.append layers26_check34 (Checks.append layers26_check35 (Checks.append layers26_check36 (Checks.append layers26_check37 layers26_check38))))))))))))))))))))))))))))))))))))))
    simpa only [Nat.zero_add] using checked ⟨j,hj⟩⟩

end Grothendieck.Harmonic.Data
