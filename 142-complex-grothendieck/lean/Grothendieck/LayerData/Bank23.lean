import Grothendieck.LayerAssembly
import Grothendieck.LayerData.Row23P00
import Grothendieck.LayerData.Row23P01
import Grothendieck.LayerData.Row23P02
import Grothendieck.LayerData.Row23P03
import Grothendieck.LayerData.Row23P04
import Grothendieck.LayerData.Row23P05
import Grothendieck.LayerData.Row23P06
import Grothendieck.LayerData.Row23P07
import Grothendieck.LayerData.Row23P08
import Grothendieck.LayerData.Row23P09
import Grothendieck.LayerData.Row23P10

namespace Grothendieck.Harmonic.Data

noncomputable def layerChunks23 : Array (Array ℤ) :=
  #[layers23p00.words, layers23p01.words, layers23p02.words, layers23p03.words, layers23p04.words, layers23p05.words, layers23p06.words, layers23p07.words, layers23p08.words, layers23p09.words, layers23p10.words]

private theorem layers23_check00 : Checks (fun j => fetchLayer layerChunks23 j = layerWord mildCov energy23 173 j) 0 16 :=
  layerBlock_checks (b := 0) layers23p00 (by decide) layerChunks23 rfl

private theorem layers23_check01 : Checks (fun j => fetchLayer layerChunks23 j = layerWord mildCov energy23 173 j) 16 16 :=
  layerBlock_checks (b := 1) layers23p01 (by decide) layerChunks23 rfl

private theorem layers23_check02 : Checks (fun j => fetchLayer layerChunks23 j = layerWord mildCov energy23 173 j) 32 16 :=
  layerBlock_checks (b := 2) layers23p02 (by decide) layerChunks23 rfl

private theorem layers23_check03 : Checks (fun j => fetchLayer layerChunks23 j = layerWord mildCov energy23 173 j) 48 16 :=
  layerBlock_checks (b := 3) layers23p03 (by decide) layerChunks23 rfl

private theorem layers23_check04 : Checks (fun j => fetchLayer layerChunks23 j = layerWord mildCov energy23 173 j) 64 16 :=
  layerBlock_checks (b := 4) layers23p04 (by decide) layerChunks23 rfl

private theorem layers23_check05 : Checks (fun j => fetchLayer layerChunks23 j = layerWord mildCov energy23 173 j) 80 16 :=
  layerBlock_checks (b := 5) layers23p05 (by decide) layerChunks23 rfl

private theorem layers23_check06 : Checks (fun j => fetchLayer layerChunks23 j = layerWord mildCov energy23 173 j) 96 16 :=
  layerBlock_checks (b := 6) layers23p06 (by decide) layerChunks23 rfl

private theorem layers23_check07 : Checks (fun j => fetchLayer layerChunks23 j = layerWord mildCov energy23 173 j) 112 16 :=
  layerBlock_checks (b := 7) layers23p07 (by decide) layerChunks23 rfl

private theorem layers23_check08 : Checks (fun j => fetchLayer layerChunks23 j = layerWord mildCov energy23 173 j) 128 16 :=
  layerBlock_checks (b := 8) layers23p08 (by decide) layerChunks23 rfl

private theorem layers23_check09 : Checks (fun j => fetchLayer layerChunks23 j = layerWord mildCov energy23 173 j) 144 16 :=
  layerBlock_checks (b := 9) layers23p09 (by decide) layerChunks23 rfl

private theorem layers23_check10 : Checks (fun j => fetchLayer layerChunks23 j = layerWord mildCov energy23 173 j) 160 13 :=
  layerBlock_checks (b := 10) layers23p10 (by decide) layerChunks23 rfl

noncomputable def layerBank23 : LayerBank mildCov energy23 173 :=
  ⟨fetchLayer layerChunks23, fun j hj => by
    have checked : Checks (fun i => fetchLayer layerChunks23 i = layerWord mildCov energy23 173 i) 0 173 := (Checks.append layers23_check00 (Checks.append layers23_check01 (Checks.append layers23_check02 (Checks.append layers23_check03 (Checks.append layers23_check04 (Checks.append layers23_check05 (Checks.append layers23_check06 (Checks.append layers23_check07 (Checks.append layers23_check08 (Checks.append layers23_check09 layers23_check10))))))))))
    simpa only [Nat.zero_add] using checked ⟨j,hj⟩⟩

end Grothendieck.Harmonic.Data
