import Grothendieck.LayerAssembly
import Grothendieck.LayerData.Row25P00
import Grothendieck.LayerData.Row25P01
import Grothendieck.LayerData.Row25P02
import Grothendieck.LayerData.Row25P03
import Grothendieck.LayerData.Row25P04
import Grothendieck.LayerData.Row25P05
import Grothendieck.LayerData.Row25P06
import Grothendieck.LayerData.Row25P07
import Grothendieck.LayerData.Row25P08
import Grothendieck.LayerData.Row25P09
import Grothendieck.LayerData.Row25P10
import Grothendieck.LayerData.Row25P11
import Grothendieck.LayerData.Row25P12
import Grothendieck.LayerData.Row25P13
import Grothendieck.LayerData.Row25P14
import Grothendieck.LayerData.Row25P15
import Grothendieck.LayerData.Row25P16
import Grothendieck.LayerData.Row25P17
import Grothendieck.LayerData.Row25P18
import Grothendieck.LayerData.Row25P19
import Grothendieck.LayerData.Row25P20
import Grothendieck.LayerData.Row25P21
import Grothendieck.LayerData.Row25P22
import Grothendieck.LayerData.Row25P23
import Grothendieck.LayerData.Row25P24
import Grothendieck.LayerData.Row25P25
import Grothendieck.LayerData.Row25P26
import Grothendieck.LayerData.Row25P27
import Grothendieck.LayerData.Row25P28
import Grothendieck.LayerData.Row25P29
import Grothendieck.LayerData.Row25P30
import Grothendieck.LayerData.Row25P31
import Grothendieck.LayerData.Row25P32
import Grothendieck.LayerData.Row25P33
import Grothendieck.LayerData.Row25P34
import Grothendieck.LayerData.Row25P35
import Grothendieck.LayerData.Row25P36
import Grothendieck.LayerData.Row25P37
import Grothendieck.LayerData.Row25P38

namespace Grothendieck.Harmonic.Data

noncomputable def layerChunks25 : Array (Array ℤ) :=
  #[layers25p00.words, layers25p01.words, layers25p02.words, layers25p03.words, layers25p04.words, layers25p05.words, layers25p06.words, layers25p07.words, layers25p08.words, layers25p09.words, layers25p10.words, layers25p11.words, layers25p12.words, layers25p13.words, layers25p14.words, layers25p15.words, layers25p16.words, layers25p17.words, layers25p18.words, layers25p19.words, layers25p20.words, layers25p21.words, layers25p22.words, layers25p23.words, layers25p24.words, layers25p25.words, layers25p26.words, layers25p27.words, layers25p28.words, layers25p29.words, layers25p30.words, layers25p31.words, layers25p32.words, layers25p33.words, layers25p34.words, layers25p35.words, layers25p36.words, layers25p37.words, layers25p38.words]

private theorem layers25_check00 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 0 16 :=
  layerBlock_checks (b := 0) layers25p00 (by decide) layerChunks25 rfl

private theorem layers25_check01 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 16 16 :=
  layerBlock_checks (b := 1) layers25p01 (by decide) layerChunks25 rfl

private theorem layers25_check02 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 32 16 :=
  layerBlock_checks (b := 2) layers25p02 (by decide) layerChunks25 rfl

private theorem layers25_check03 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 48 16 :=
  layerBlock_checks (b := 3) layers25p03 (by decide) layerChunks25 rfl

private theorem layers25_check04 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 64 16 :=
  layerBlock_checks (b := 4) layers25p04 (by decide) layerChunks25 rfl

private theorem layers25_check05 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 80 16 :=
  layerBlock_checks (b := 5) layers25p05 (by decide) layerChunks25 rfl

private theorem layers25_check06 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 96 16 :=
  layerBlock_checks (b := 6) layers25p06 (by decide) layerChunks25 rfl

private theorem layers25_check07 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 112 16 :=
  layerBlock_checks (b := 7) layers25p07 (by decide) layerChunks25 rfl

private theorem layers25_check08 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 128 16 :=
  layerBlock_checks (b := 8) layers25p08 (by decide) layerChunks25 rfl

private theorem layers25_check09 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 144 16 :=
  layerBlock_checks (b := 9) layers25p09 (by decide) layerChunks25 rfl

private theorem layers25_check10 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 160 16 :=
  layerBlock_checks (b := 10) layers25p10 (by decide) layerChunks25 rfl

private theorem layers25_check11 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 176 16 :=
  layerBlock_checks (b := 11) layers25p11 (by decide) layerChunks25 rfl

private theorem layers25_check12 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 192 16 :=
  layerBlock_checks (b := 12) layers25p12 (by decide) layerChunks25 rfl

private theorem layers25_check13 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 208 16 :=
  layerBlock_checks (b := 13) layers25p13 (by decide) layerChunks25 rfl

private theorem layers25_check14 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 224 16 :=
  layerBlock_checks (b := 14) layers25p14 (by decide) layerChunks25 rfl

private theorem layers25_check15 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 240 16 :=
  layerBlock_checks (b := 15) layers25p15 (by decide) layerChunks25 rfl

private theorem layers25_check16 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 256 16 :=
  layerBlock_checks (b := 16) layers25p16 (by decide) layerChunks25 rfl

private theorem layers25_check17 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 272 16 :=
  layerBlock_checks (b := 17) layers25p17 (by decide) layerChunks25 rfl

private theorem layers25_check18 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 288 16 :=
  layerBlock_checks (b := 18) layers25p18 (by decide) layerChunks25 rfl

private theorem layers25_check19 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 304 16 :=
  layerBlock_checks (b := 19) layers25p19 (by decide) layerChunks25 rfl

private theorem layers25_check20 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 320 16 :=
  layerBlock_checks (b := 20) layers25p20 (by decide) layerChunks25 rfl

private theorem layers25_check21 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 336 16 :=
  layerBlock_checks (b := 21) layers25p21 (by decide) layerChunks25 rfl

private theorem layers25_check22 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 352 16 :=
  layerBlock_checks (b := 22) layers25p22 (by decide) layerChunks25 rfl

private theorem layers25_check23 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 368 16 :=
  layerBlock_checks (b := 23) layers25p23 (by decide) layerChunks25 rfl

private theorem layers25_check24 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 384 16 :=
  layerBlock_checks (b := 24) layers25p24 (by decide) layerChunks25 rfl

private theorem layers25_check25 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 400 16 :=
  layerBlock_checks (b := 25) layers25p25 (by decide) layerChunks25 rfl

private theorem layers25_check26 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 416 16 :=
  layerBlock_checks (b := 26) layers25p26 (by decide) layerChunks25 rfl

private theorem layers25_check27 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 432 16 :=
  layerBlock_checks (b := 27) layers25p27 (by decide) layerChunks25 rfl

private theorem layers25_check28 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 448 16 :=
  layerBlock_checks (b := 28) layers25p28 (by decide) layerChunks25 rfl

private theorem layers25_check29 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 464 16 :=
  layerBlock_checks (b := 29) layers25p29 (by decide) layerChunks25 rfl

private theorem layers25_check30 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 480 16 :=
  layerBlock_checks (b := 30) layers25p30 (by decide) layerChunks25 rfl

private theorem layers25_check31 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 496 16 :=
  layerBlock_checks (b := 31) layers25p31 (by decide) layerChunks25 rfl

private theorem layers25_check32 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 512 16 :=
  layerBlock_checks (b := 32) layers25p32 (by decide) layerChunks25 rfl

private theorem layers25_check33 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 528 16 :=
  layerBlock_checks (b := 33) layers25p33 (by decide) layerChunks25 rfl

private theorem layers25_check34 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 544 16 :=
  layerBlock_checks (b := 34) layers25p34 (by decide) layerChunks25 rfl

private theorem layers25_check35 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 560 16 :=
  layerBlock_checks (b := 35) layers25p35 (by decide) layerChunks25 rfl

private theorem layers25_check36 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 576 16 :=
  layerBlock_checks (b := 36) layers25p36 (by decide) layerChunks25 rfl

private theorem layers25_check37 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 592 16 :=
  layerBlock_checks (b := 37) layers25p37 (by decide) layerChunks25 rfl

private theorem layers25_check38 : Checks (fun j => fetchLayer layerChunks25 j = layerWord strongCov energy25 610 j) 608 2 :=
  layerBlock_checks (b := 38) layers25p38 (by decide) layerChunks25 rfl

noncomputable def layerBank25 : LayerBank strongCov energy25 610 :=
  ⟨fetchLayer layerChunks25, fun j hj => by
    have checked : Checks (fun i => fetchLayer layerChunks25 i = layerWord strongCov energy25 610 i) 0 610 := (Checks.append layers25_check00 (Checks.append layers25_check01 (Checks.append layers25_check02 (Checks.append layers25_check03 (Checks.append layers25_check04 (Checks.append layers25_check05 (Checks.append layers25_check06 (Checks.append layers25_check07 (Checks.append layers25_check08 (Checks.append layers25_check09 (Checks.append layers25_check10 (Checks.append layers25_check11 (Checks.append layers25_check12 (Checks.append layers25_check13 (Checks.append layers25_check14 (Checks.append layers25_check15 (Checks.append layers25_check16 (Checks.append layers25_check17 (Checks.append layers25_check18 (Checks.append layers25_check19 (Checks.append layers25_check20 (Checks.append layers25_check21 (Checks.append layers25_check22 (Checks.append layers25_check23 (Checks.append layers25_check24 (Checks.append layers25_check25 (Checks.append layers25_check26 (Checks.append layers25_check27 (Checks.append layers25_check28 (Checks.append layers25_check29 (Checks.append layers25_check30 (Checks.append layers25_check31 (Checks.append layers25_check32 (Checks.append layers25_check33 (Checks.append layers25_check34 (Checks.append layers25_check35 (Checks.append layers25_check36 (Checks.append layers25_check37 layers25_check38))))))))))))))))))))))))))))))))))))))
    simpa only [Nat.zero_add] using checked ⟨j,hj⟩⟩

end Grothendieck.Harmonic.Data
