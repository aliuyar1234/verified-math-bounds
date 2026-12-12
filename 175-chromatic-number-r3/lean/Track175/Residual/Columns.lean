module

public import Track175.Residual.Banks.C0000
public import Track175.Residual.Banks.C0001
public import Track175.Residual.Banks.C0002
public import Track175.Residual.Banks.C0003
public import Track175.Residual.Banks.C0004
public import Track175.Residual.Banks.C0005
public import Track175.Residual.Banks.C0006
public import Track175.Residual.Banks.C0007
public import Track175.Residual.Banks.C0008
public import Track175.Residual.Banks.C0009
public import Track175.Residual.Banks.C0010
public import Track175.Residual.Banks.C0011
public import Track175.Residual.Banks.C0012
public import Track175.Residual.Banks.C0013
public import Track175.Residual.Banks.C0014
public import Track175.Residual.Banks.C0015
public import Track175.Residual.Banks.C0016
public import Track175.Residual.Banks.C0017
public import Track175.Residual.Banks.C0101
public import Track175.Residual.Banks.C0102
public import Track175.Residual.Banks.C0103
public import Track175.Residual.Banks.C0104
public import Track175.Residual.Banks.C0105
public import Track175.Residual.Banks.C0106
public import Track175.Residual.Banks.C0107
public import Track175.Residual.Banks.C0108
public import Track175.Residual.Banks.C0109
public import Track175.Residual.Banks.C0110
public import Track175.Residual.Banks.C0111
public import Track175.Residual.Banks.C0112
public import Track175.Residual.Banks.C0113
public import Track175.Residual.Banks.C0114
public import Track175.Residual.Banks.C0115
public import Track175.Residual.Banks.C0116
public import Track175.Residual.Banks.C0117
public import Track175.Residual.Banks.C0202
public import Track175.Residual.Banks.C0203
public import Track175.Residual.Banks.C0204
public import Track175.Residual.Banks.C0205
public import Track175.Residual.Banks.C0206
public import Track175.Residual.Banks.C0207
public import Track175.Residual.Banks.C0208
public import Track175.Residual.Banks.C0209
public import Track175.Residual.Banks.C0210
public import Track175.Residual.Banks.C0211
public import Track175.Residual.Banks.C0212
public import Track175.Residual.Banks.C0213
public import Track175.Residual.Banks.C0214
public import Track175.Residual.Banks.C0215
public import Track175.Residual.Banks.C0216
public import Track175.Residual.Banks.C0217
public import Track175.Residual.Banks.C0303
public import Track175.Residual.Banks.C0304
public import Track175.Residual.Banks.C0305
public import Track175.Residual.Banks.C0306
public import Track175.Residual.Banks.C0307
public import Track175.Residual.Banks.C0308
public import Track175.Residual.Banks.C0309
public import Track175.Residual.Banks.C0310
public import Track175.Residual.Banks.C0311
public import Track175.Residual.Banks.C0312
public import Track175.Residual.Banks.C0313
public import Track175.Residual.Banks.C0314
public import Track175.Residual.Banks.C0315
public import Track175.Residual.Banks.C0316

public import Track175.Residual.Banks.Bundle00
public import Track175.Residual.Banks.Bundle01
public import Track175.Residual.Banks.Bundle02
public import Track175.Residual.Banks.Bundle03
public import Track175.Residual.Banks.Bundle04
public import Track175.Residual.Banks.Bundle05
public import Track175.Residual.Banks.Bundle06
public import Track175.Residual.Banks.Bundle07
public import Track175.Residual.Banks.Bundle08
public import Track175.Residual.Banks.Bundle09
public import Track175.Residual.Banks.Bundle10
public import Track175.Residual.Banks.Bundle11
public import Track175.Residual.Banks.Bundle12
public import Track175.Residual.Banks.Bundle13
public import Track175.Residual.Banks.Bundle14
public import Track175.Residual.Banks.Bundle15
public import Track175.Residual.Banks.Bundle16
public import Track175.Residual.Banks.Bundle17
public import Track175.Residual.Banks.Bundle18

@[expose] public section

namespace Track175.Words
open Data
structure Cell where
  r : ℕ
  s : ℕ
  links : List Link
  z : ℤ

def Cell.Valid (c : Cell) := Certified c.r c.s c.links c.z

def Valid (l : List Cell) := ∀ c ∈ l, c.Valid

theorem cons {c : Cell} {cs : List Cell} (h : c.Valid) (hs : Valid cs) :
    Valid (c :: cs) := by
  intro u hu
  rcases List.mem_cons.mp hu with he | hm
  · exact he.symm ▸ h
  · exact hs _ hm

theorem nil : Valid [] := by simp [Valid]

set_option maxHeartbeats 0
set_option maxRecDepth 8192

noncomputable def row00 : List Cell := [
  ⟨48, 48, c0000, c0000Word⟩,
  ⟨48, 78, c0001, c0001Word⟩,
  ⟨48, 125, c0002, c0002Word⟩,
  ⟨48, 203, c0003, c0003Word⟩,
  ⟨48, 250, c0004, c0004Word⟩,
  ⟨48, 375, c0005, c0005Word⟩,
  ⟨48, 500, c0006, c0006Word⟩,
  ⟨48, 625, c0007, c0007Word⟩,
  ⟨48, 750, c0008, c0008Word⟩,
  ⟨48, 875, c0009, c0009Word⟩,
  ⟨48, 945, c0010, c0010Word⟩,
  ⟨48, 978, c0011, c0011Word⟩,
  ⟨48, 1010, c0012, c0012Word⟩,
  ⟨48, 1055, c0013, c0013Word⟩,
  ⟨48, 1125, c0014, c0014Word⟩,
  ⟨48, 1250, c0015, c0015Word⟩,
  ⟨48, 1375, c0016, c0016Word⟩,
  ⟨48, 1500, c0017, c0017Word⟩]

theorem valid00 : Valid row00 := by
  unfold row00
  refine cons c0000Checked ?_
  refine cons c0001Checked ?_
  refine cons c0002Checked ?_
  refine cons c0003Checked ?_
  refine cons c0004Checked ?_
  refine cons c0005Checked ?_
  refine cons c0006Checked ?_
  refine cons c0007Checked ?_
  refine cons c0008Checked ?_
  refine cons c0009Checked ?_
  refine cons c0010Checked ?_
  refine cons c0011Checked ?_
  refine cons c0012Checked ?_
  refine cons c0013Checked ?_
  refine cons c0014Checked ?_
  refine cons c0015Checked ?_
  refine cons c0016Checked ?_
  refine cons c0017Checked ?_
  exact nil

noncomputable def row01 : List Cell := [
  ⟨78, 78, c0101, c0101Word⟩,
  ⟨78, 125, c0102, c0102Word⟩,
  ⟨78, 203, c0103, c0103Word⟩,
  ⟨78, 250, c0104, c0104Word⟩,
  ⟨78, 375, c0105, c0105Word⟩,
  ⟨78, 500, c0106, c0106Word⟩,
  ⟨78, 625, c0107, c0107Word⟩,
  ⟨78, 750, c0108, c0108Word⟩,
  ⟨78, 875, c0109, c0109Word⟩,
  ⟨78, 945, c0110, c0110Word⟩,
  ⟨78, 978, c0111, c0111Word⟩,
  ⟨78, 1010, c0112, c0112Word⟩,
  ⟨78, 1055, c0113, c0113Word⟩,
  ⟨78, 1125, c0114, c0114Word⟩,
  ⟨78, 1250, c0115, c0115Word⟩,
  ⟨78, 1375, c0116, c0116Word⟩,
  ⟨78, 1500, c0117, c0117Word⟩]

theorem valid01 : Valid row01 := by
  unfold row01
  refine cons c0101Checked ?_
  refine cons c0102Checked ?_
  refine cons c0103Checked ?_
  refine cons c0104Checked ?_
  refine cons c0105Checked ?_
  refine cons c0106Checked ?_
  refine cons c0107Checked ?_
  refine cons c0108Checked ?_
  refine cons c0109Checked ?_
  refine cons c0110Checked ?_
  refine cons c0111Checked ?_
  refine cons c0112Checked ?_
  refine cons c0113Checked ?_
  refine cons c0114Checked ?_
  refine cons c0115Checked ?_
  refine cons c0116Checked ?_
  refine cons c0117Checked ?_
  exact nil

noncomputable def row02 : List Cell := [
  ⟨125, 125, c0202, c0202Word⟩,
  ⟨125, 203, c0203, c0203Word⟩,
  ⟨125, 250, c0204, c0204Word⟩,
  ⟨125, 375, c0205, c0205Word⟩,
  ⟨125, 500, c0206, c0206Word⟩,
  ⟨125, 625, c0207, c0207Word⟩,
  ⟨125, 750, c0208, c0208Word⟩,
  ⟨125, 875, c0209, c0209Word⟩,
  ⟨125, 945, c0210, c0210Word⟩,
  ⟨125, 978, c0211, c0211Word⟩,
  ⟨125, 1010, c0212, c0212Word⟩,
  ⟨125, 1055, c0213, c0213Word⟩,
  ⟨125, 1125, c0214, c0214Word⟩,
  ⟨125, 1250, c0215, c0215Word⟩,
  ⟨125, 1375, c0216, c0216Word⟩,
  ⟨125, 1500, c0217, c0217Word⟩]

theorem valid02 : Valid row02 := by
  unfold row02
  refine cons c0202Checked ?_
  refine cons c0203Checked ?_
  refine cons c0204Checked ?_
  refine cons c0205Checked ?_
  refine cons c0206Checked ?_
  refine cons c0207Checked ?_
  refine cons c0208Checked ?_
  refine cons c0209Checked ?_
  refine cons c0210Checked ?_
  refine cons c0211Checked ?_
  refine cons c0212Checked ?_
  refine cons c0213Checked ?_
  refine cons c0214Checked ?_
  refine cons c0215Checked ?_
  refine cons c0216Checked ?_
  refine cons c0217Checked ?_
  exact nil

noncomputable def row03 : List Cell := [
  ⟨203, 203, c0303, c0303Word⟩,
  ⟨203, 250, c0304, c0304Word⟩,
  ⟨203, 375, c0305, c0305Word⟩,
  ⟨203, 500, c0306, c0306Word⟩,
  ⟨203, 625, c0307, c0307Word⟩,
  ⟨203, 750, c0308, c0308Word⟩,
  ⟨203, 875, c0309, c0309Word⟩,
  ⟨203, 945, c0310, c0310Word⟩,
  ⟨203, 978, c0311, c0311Word⟩,
  ⟨203, 1010, c0312, c0312Word⟩,
  ⟨203, 1055, c0313, c0313Word⟩,
  ⟨203, 1125, c0314, c0314Word⟩,
  ⟨203, 1250, c0315, c0315Word⟩,
  ⟨203, 1375, c0316, c0316Word⟩,
  ⟨203, 1500, c0317, c0317Word⟩]

theorem valid03 : Valid row03 := by
  unfold row03
  refine cons c0303Checked ?_
  refine cons c0304Checked ?_
  refine cons c0305Checked ?_
  refine cons c0306Checked ?_
  refine cons c0307Checked ?_
  refine cons c0308Checked ?_
  refine cons c0309Checked ?_
  refine cons c0310Checked ?_
  refine cons c0311Checked ?_
  refine cons c0312Checked ?_
  refine cons c0313Checked ?_
  refine cons c0314Checked ?_
  refine cons c0315Checked ?_
  refine cons c0316Checked ?_
  refine cons c0317Checked ?_
  exact nil

noncomputable def row04 : List Cell := [
  ⟨250, 250, c0404, c0404Word⟩,
  ⟨250, 375, c0405, c0405Word⟩,
  ⟨250, 500, c0406, c0406Word⟩,
  ⟨250, 625, c0407, c0407Word⟩,
  ⟨250, 750, c0408, c0408Word⟩,
  ⟨250, 875, c0409, c0409Word⟩,
  ⟨250, 945, c0410, c0410Word⟩,
  ⟨250, 978, c0411, c0411Word⟩,
  ⟨250, 1010, c0412, c0412Word⟩,
  ⟨250, 1055, c0413, c0413Word⟩,
  ⟨250, 1125, c0414, c0414Word⟩,
  ⟨250, 1250, c0415, c0415Word⟩,
  ⟨250, 1375, c0416, c0416Word⟩,
  ⟨250, 1500, c0417, c0417Word⟩]

theorem valid04 : Valid row04 := by
  unfold row04
  refine cons c0404Checked ?_
  refine cons c0405Checked ?_
  refine cons c0406Checked ?_
  refine cons c0407Checked ?_
  refine cons c0408Checked ?_
  refine cons c0409Checked ?_
  refine cons c0410Checked ?_
  refine cons c0411Checked ?_
  refine cons c0412Checked ?_
  refine cons c0413Checked ?_
  refine cons c0414Checked ?_
  refine cons c0415Checked ?_
  refine cons c0416Checked ?_
  refine cons c0417Checked ?_
  exact nil

noncomputable def row05 : List Cell := [
  ⟨375, 375, c0505, c0505Word⟩,
  ⟨375, 500, c0506, c0506Word⟩,
  ⟨375, 625, c0507, c0507Word⟩,
  ⟨375, 750, c0508, c0508Word⟩,
  ⟨375, 875, c0509, c0509Word⟩,
  ⟨375, 945, c0510, c0510Word⟩,
  ⟨375, 978, c0511, c0511Word⟩,
  ⟨375, 1010, c0512, c0512Word⟩,
  ⟨375, 1055, c0513, c0513Word⟩,
  ⟨375, 1125, c0514, c0514Word⟩,
  ⟨375, 1250, c0515, c0515Word⟩,
  ⟨375, 1375, c0516, c0516Word⟩,
  ⟨375, 1500, c0517, c0517Word⟩]

theorem valid05 : Valid row05 := by
  unfold row05
  refine cons c0505Checked ?_
  refine cons c0506Checked ?_
  refine cons c0507Checked ?_
  refine cons c0508Checked ?_
  refine cons c0509Checked ?_
  refine cons c0510Checked ?_
  refine cons c0511Checked ?_
  refine cons c0512Checked ?_
  refine cons c0513Checked ?_
  refine cons c0514Checked ?_
  refine cons c0515Checked ?_
  refine cons c0516Checked ?_
  refine cons c0517Checked ?_
  exact nil

noncomputable def row06 : List Cell := [
  ⟨500, 500, c0606, c0606Word⟩,
  ⟨500, 625, c0607, c0607Word⟩,
  ⟨500, 750, c0608, c0608Word⟩,
  ⟨500, 875, c0609, c0609Word⟩,
  ⟨500, 945, c0610, c0610Word⟩,
  ⟨500, 978, c0611, c0611Word⟩,
  ⟨500, 1010, c0612, c0612Word⟩,
  ⟨500, 1055, c0613, c0613Word⟩,
  ⟨500, 1125, c0614, c0614Word⟩,
  ⟨500, 1250, c0615, c0615Word⟩,
  ⟨500, 1375, c0616, c0616Word⟩,
  ⟨500, 1500, c0617, c0617Word⟩]

theorem valid06 : Valid row06 := by
  unfold row06
  refine cons c0606Checked ?_
  refine cons c0607Checked ?_
  refine cons c0608Checked ?_
  refine cons c0609Checked ?_
  refine cons c0610Checked ?_
  refine cons c0611Checked ?_
  refine cons c0612Checked ?_
  refine cons c0613Checked ?_
  refine cons c0614Checked ?_
  refine cons c0615Checked ?_
  refine cons c0616Checked ?_
  refine cons c0617Checked ?_
  exact nil

noncomputable def row07 : List Cell := [
  ⟨625, 625, c0707, c0707Word⟩,
  ⟨625, 750, c0708, c0708Word⟩,
  ⟨625, 875, c0709, c0709Word⟩,
  ⟨625, 945, c0710, c0710Word⟩,
  ⟨625, 978, c0711, c0711Word⟩,
  ⟨625, 1010, c0712, c0712Word⟩,
  ⟨625, 1055, c0713, c0713Word⟩,
  ⟨625, 1125, c0714, c0714Word⟩,
  ⟨625, 1250, c0715, c0715Word⟩,
  ⟨625, 1375, c0716, c0716Word⟩,
  ⟨625, 1500, c0717, c0717Word⟩]

theorem valid07 : Valid row07 := by
  unfold row07
  refine cons c0707Checked ?_
  refine cons c0708Checked ?_
  refine cons c0709Checked ?_
  refine cons c0710Checked ?_
  refine cons c0711Checked ?_
  refine cons c0712Checked ?_
  refine cons c0713Checked ?_
  refine cons c0714Checked ?_
  refine cons c0715Checked ?_
  refine cons c0716Checked ?_
  refine cons c0717Checked ?_
  exact nil

noncomputable def row08 : List Cell := [
  ⟨750, 750, c0808, c0808Word⟩,
  ⟨750, 875, c0809, c0809Word⟩,
  ⟨750, 945, c0810, c0810Word⟩,
  ⟨750, 978, c0811, c0811Word⟩,
  ⟨750, 1010, c0812, c0812Word⟩,
  ⟨750, 1055, c0813, c0813Word⟩,
  ⟨750, 1125, c0814, c0814Word⟩,
  ⟨750, 1250, c0815, c0815Word⟩,
  ⟨750, 1375, c0816, c0816Word⟩,
  ⟨750, 1500, c0817, c0817Word⟩]

theorem valid08 : Valid row08 := by
  unfold row08
  refine cons c0808Checked ?_
  refine cons c0809Checked ?_
  refine cons c0810Checked ?_
  refine cons c0811Checked ?_
  refine cons c0812Checked ?_
  refine cons c0813Checked ?_
  refine cons c0814Checked ?_
  refine cons c0815Checked ?_
  refine cons c0816Checked ?_
  refine cons c0817Checked ?_
  exact nil

noncomputable def row09 : List Cell := [
  ⟨875, 875, c0909, c0909Word⟩,
  ⟨875, 945, c0910, c0910Word⟩,
  ⟨875, 978, c0911, c0911Word⟩,
  ⟨875, 1010, c0912, c0912Word⟩,
  ⟨875, 1055, c0913, c0913Word⟩,
  ⟨875, 1125, c0914, c0914Word⟩,
  ⟨875, 1250, c0915, c0915Word⟩,
  ⟨875, 1375, c0916, c0916Word⟩,
  ⟨875, 1500, c0917, c0917Word⟩]

theorem valid09 : Valid row09 := by
  unfold row09
  refine cons c0909Checked ?_
  refine cons c0910Checked ?_
  refine cons c0911Checked ?_
  refine cons c0912Checked ?_
  refine cons c0913Checked ?_
  refine cons c0914Checked ?_
  refine cons c0915Checked ?_
  refine cons c0916Checked ?_
  refine cons c0917Checked ?_
  exact nil

noncomputable def row10 : List Cell := [
  ⟨945, 945, c1010, c1010Word⟩,
  ⟨945, 978, c1011, c1011Word⟩,
  ⟨945, 1010, c1012, c1012Word⟩,
  ⟨945, 1055, c1013, c1013Word⟩,
  ⟨945, 1125, c1014, c1014Word⟩,
  ⟨945, 1250, c1015, c1015Word⟩,
  ⟨945, 1375, c1016, c1016Word⟩,
  ⟨945, 1500, c1017, c1017Word⟩]

theorem valid10 : Valid row10 := by
  unfold row10
  refine cons c1010Checked ?_
  refine cons c1011Checked ?_
  refine cons c1012Checked ?_
  refine cons c1013Checked ?_
  refine cons c1014Checked ?_
  refine cons c1015Checked ?_
  refine cons c1016Checked ?_
  refine cons c1017Checked ?_
  exact nil

noncomputable def row11 : List Cell := [
  ⟨978, 978, c1111, c1111Word⟩,
  ⟨978, 1010, c1112, c1112Word⟩,
  ⟨978, 1055, c1113, c1113Word⟩,
  ⟨978, 1125, c1114, c1114Word⟩,
  ⟨978, 1250, c1115, c1115Word⟩,
  ⟨978, 1375, c1116, c1116Word⟩,
  ⟨978, 1500, c1117, c1117Word⟩]

theorem valid11 : Valid row11 := by
  unfold row11
  refine cons c1111Checked ?_
  refine cons c1112Checked ?_
  refine cons c1113Checked ?_
  refine cons c1114Checked ?_
  refine cons c1115Checked ?_
  refine cons c1116Checked ?_
  refine cons c1117Checked ?_
  exact nil

noncomputable def row12 : List Cell := [
  ⟨1010, 1010, c1212, c1212Word⟩,
  ⟨1010, 1055, c1213, c1213Word⟩,
  ⟨1010, 1125, c1214, c1214Word⟩,
  ⟨1010, 1250, c1215, c1215Word⟩,
  ⟨1010, 1375, c1216, c1216Word⟩,
  ⟨1010, 1500, c1217, c1217Word⟩]

theorem valid12 : Valid row12 := by
  unfold row12
  refine cons c1212Checked ?_
  refine cons c1213Checked ?_
  refine cons c1214Checked ?_
  refine cons c1215Checked ?_
  refine cons c1216Checked ?_
  refine cons c1217Checked ?_
  exact nil

noncomputable def row13 : List Cell := [
  ⟨1055, 1055, c1313, c1313Word⟩,
  ⟨1055, 1125, c1314, c1314Word⟩,
  ⟨1055, 1250, c1315, c1315Word⟩,
  ⟨1055, 1375, c1316, c1316Word⟩,
  ⟨1055, 1500, c1317, c1317Word⟩]

theorem valid13 : Valid row13 := by
  unfold row13
  refine cons c1313Checked ?_
  refine cons c1314Checked ?_
  refine cons c1315Checked ?_
  refine cons c1316Checked ?_
  refine cons c1317Checked ?_
  exact nil

noncomputable def row14 : List Cell := [
  ⟨1125, 1125, c1414, c1414Word⟩,
  ⟨1125, 1250, c1415, c1415Word⟩,
  ⟨1125, 1375, c1416, c1416Word⟩,
  ⟨1125, 1500, c1417, c1417Word⟩]

theorem valid14 : Valid row14 := by
  unfold row14
  refine cons c1414Checked ?_
  refine cons c1415Checked ?_
  refine cons c1416Checked ?_
  refine cons c1417Checked ?_
  exact nil

noncomputable def row15 : List Cell := [
  ⟨1250, 1250, c1515, c1515Word⟩,
  ⟨1250, 1375, c1516, c1516Word⟩,
  ⟨1250, 1500, c1517, c1517Word⟩]

theorem valid15 : Valid row15 := by
  unfold row15
  refine cons c1515Checked ?_
  refine cons c1516Checked ?_
  refine cons c1517Checked ?_
  exact nil

noncomputable def row16 : List Cell := [
  ⟨1375, 1375, c1616, c1616Word⟩,
  ⟨1375, 1500, c1617, c1617Word⟩]

theorem valid16 : Valid row16 := by
  unfold row16
  refine cons c1616Checked ?_
  refine cons c1617Checked ?_
  exact nil

noncomputable def row17 : List Cell := [
  ⟨1500, 1500, c1717, c1717Word⟩]

theorem valid17 : Valid row17 := by
  unfold row17
  refine cons c1717Checked ?_
  exact nil

noncomputable def rows : List (List Cell) := [
  row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17]

theorem valid : ∀ row ∈ rows, Valid row := by
  simp only [rows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨valid00, valid01, valid02, valid03, valid04, valid05, valid06, valid07, valid08, valid09, valid10, valid11, valid12, valid13, valid14, valid15, valid16, valid17⟩

end Track175.Words
