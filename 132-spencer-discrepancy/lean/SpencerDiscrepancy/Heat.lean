import SpencerDiscrepancy.Envelope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The two even heat polynomials, the heat equation and the numerical wall budgets. -/

namespace SpencerDiscrepancy.Heat

noncomputable section

structure Term where
  coefficient : ℝ
  timeDegree : ℕ
  scoreDegree : ℕ

def evalTerm (m : Term) (v y : ℝ) : ℝ := m.coefficient * v^m.timeDegree * y^m.scoreDegree

def dtTerm (m : Term) : Term :=
  ⟨m.coefficient*m.timeDegree, m.timeDegree-1,m.scoreDegree⟩

def dyTerm (m : Term) : Term :=
  ⟨m.coefficient*m.scoreDegree, m.timeDegree,m.scoreDegree-1⟩

def eval (ms : List Term) (v y : ℝ) : ℝ := (ms.map (fun m ↦ evalTerm m v y)).sum

def dt (ms : List Term) := ms.map dtTerm
def dy (ms : List Term) := ms.map dyTerm

theorem time_deriv (ms : List Term) (v y : ℝ) :
    HasDerivAt (fun t ↦ eval ms t y) (eval (dt ms) v y) v := by
  induction ms with
  | nil => simpa [eval,dt] using hasDerivAt_const v (0:ℝ)
  | cons m ms ih =>
    have h := ((((hasDerivAt_pow m.timeDegree v).const_mul m.coefficient).mul_const (y^m.scoreDegree)).add ih)
    convert h using 1
    · rfl
    · change m.coefficient * m.timeDegree * v ^ (m.timeDegree-1) * y ^ m.scoreDegree +
          eval (dt ms) v y = _
      ring

theorem score_deriv (ms : List Term) (v y : ℝ) :
    HasDerivAt (eval ms v) (eval (dy ms) v y) y := by
  induction ms with
  | nil => exact hasDerivAt_const y (0:ℝ)
  | cons m ms ih =>
    have h := ((hasDerivAt_pow m.scoreDegree y).const_mul (m.coefficient*v^m.timeDegree)).add ih
    convert h using 1
    · rfl
    · simp [eval,dy,evalTerm,dyTerm]; ring

def wall : ℝ := 296/125

def termsA : List Term := [
  ⟨11133/40000, 0, 0⟩,
  ⟨2329475/2803712, 0, 2⟩,
  ⟨2329475/2803712, 1, 0⟩,
  ⟨3150234375/30706253824, 0, 4⟩,
  ⟨9450703125/15353126912, 1, 2⟩,
  ⟨9450703125/30706253824, 2, 0⟩,
  ⟨3138207830488681793212890625/3619016137756230725040789782528, 0, 12⟩,
  ⟨103560858406126499176025390625/1809508068878115362520394891264, 1, 10⟩,
  ⟨4660238628275692462921142578125/3619016137756230725040789782528, 2, 8⟩,
  ⟨10873890132643282413482666015625/904754034439057681260197445632, 3, 6⟩,
  ⟨163108351989649236202239990234375/3619016137756230725040789782528, 4, 4⟩,
  ⟨97865011193789541721343994140625/1809508068878115362520394891264, 5, 2⟩,
  ⟨32621670397929847240447998046875/3619016137756230725040789782528, 6, 0⟩,
  ⟨168719205273504258002503775060176849365234375/26658408659214227068276556841949867879992735563776, 0, 20⟩,
  ⟨16028324500982904510237858630716800689697265625/13329204329607113534138278420974933939996367781888, 1, 18⟩,
  ⟨2452333648650384390066392370499670505523681640625/26658408659214227068276556841949867879992735563776, 2, 16⟩,
  ⟨12261668243251921950331961852498352527618408203125/3332301082401778383534569605243733484999091945472, 3, 14⟩,
  ⟨1115811810135924897480208528577350080013275146484375/13329204329607113534138278420974933939996367781888, 4, 12⟩,
  ⟨7364357946897104323369376288610510528087615966796875/6664602164803556767069139210487466969998183890944, 5, 10⟩,
  ⟨110465369203456564850540644329157657921314239501953125/13329204329607113534138278420974933939996367781888, 6, 8⟩,
  ⟨110465369203456564850540644329157657921314239501953125/3332301082401778383534569605243733484999091945472, 7, 6⟩,
  ⟨1656980538051848472758109664937364868819713592529296875/26658408659214227068276556841949867879992735563776, 8, 4⟩,
  ⟨552326846017282824252703221645788289606571197509765625/13329204329607113534138278420974933939996367781888, 9, 2⟩,
  ⟨110465369203456564850540644329157657921314239501953125/26658408659214227068276556841949867879992735563776, 10, 0⟩]

theorem heatA (v y : ℝ) :
    2*eval (dt termsA) v y = eval (dy (dy termsA)) v y := by
  norm_num [termsA,eval,dt,dy,evalTerm,dtTerm,dyTerm]
  ring

theorem curvatureA {v : ℝ} (hv : 0 ≤ v) (y : ℝ) :
    0 ≤ eval (dy (dy termsA)) v y := by
  norm_num [termsA,eval,dt,dy,evalTerm,dtTerm,dyTerm]
  positivity

theorem centerA (v : ℝ) : eval termsA v 0 = Envelope.centerA v := by
  norm_num [termsA,eval,evalTerm,Envelope.centerA]
  ring

theorem baselineA {v : ℝ} (hv : 0 ≤ v) (y : ℝ) : eval termsA 0 y ≤ eval termsA v y := by
  norm_num [termsA,eval,evalTerm]
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem minimumA (y : ℝ) : eval termsA 0 0 ≤ eval termsA 0 y := by
  rw [← sub_nonneg]
  norm_num [termsA,eval,evalTerm]
  ring_nf
  positivity

theorem symmetricA (v y : ℝ) : eval termsA v (-y) = eval termsA v y := by
  norm_num [termsA,eval,evalTerm]

theorem wall_budgetA :
    eval termsA (Envelope.variance 0) 0 - eval termsA 0 0 <
      (9/10000 : ℝ)*(eval termsA 0 wall - eval termsA 0 0) := by
  norm_num [termsA,eval,evalTerm,Envelope.variance,wall]

def termsB : List Term := [
  ⟨56293/200000, 0, 0⟩,
  ⟨2294625/2803712, 0, 2⟩,
  ⟨2294625/2803712, 1, 0⟩,
  ⟨24919921875/245650030592, 0, 4⟩,
  ⟨74759765625/122825015296, 1, 2⟩,
  ⟨74759765625/245650030592, 2, 0⟩,
  ⟨3096298314630985260009765625/3619016137756230725040789782528, 0, 12⟩,
  ⟨102177844382822513580322265625/1809508068878115362520394891264, 1, 10⟩,
  ⟨4598002997227013111114501953125/3619016137756230725040789782528, 2, 8⟩,
  ⟨10728673660196363925933837890625/904754034439057681260197445632, 3, 6⟩,
  ⟨160930104902945458889007568359375/3619016137756230725040789782528, 4, 4⟩,
  ⟨96558062941767275333404541015625/1809508068878115362520394891264, 5, 2⟩,
  ⟨32186020980589091777801513671875/3619016137756230725040789782528, 6, 0⟩,
  ⟨166429370285214872637880034744739532470703125/26658408659214227068276556841949867879992735563776, 0, 20⟩,
  ⟨15810790177095412900598603300750255584716796875/13329204329607113534138278420974933939996367781888, 1, 18⟩,
  ⟨2419050897095598173791586305014789104461669921875/26658408659214227068276556841949867879992735563776, 2, 16⟩,
  ⟨12095254485477990868957931525073945522308349609375/3332301082401778383534569605243733484999091945472, 3, 14⟩,
  ⟨1100668158178497169075171768781729042530059814453125/13329204329607113534138278420974933939996367781888, 4, 12⟩,
  ⟨7264409843978081315896133673959411680698394775390625/6664602164803556767069139210487466969998183890944, 5, 10⟩,
  ⟨108966147659671219738442005109391175210475921630859375/13329204329607113534138278420974933939996367781888, 6, 8⟩,
  ⟨108966147659671219738442005109391175210475921630859375/3332301082401778383534569605243733484999091945472, 7, 6⟩,
  ⟨1634492214895068296076630076640867628157138824462890625/26658408659214227068276556841949867879992735563776, 8, 4⟩,
  ⟨544830738298356098692210025546955876052379608154296875/13329204329607113534138278420974933939996367781888, 9, 2⟩,
  ⟨108966147659671219738442005109391175210475921630859375/26658408659214227068276556841949867879992735563776, 10, 0⟩]

theorem heatB (v y : ℝ) :
    2*eval (dt termsB) v y = eval (dy (dy termsB)) v y := by
  norm_num [termsB,eval,dt,dy,evalTerm,dtTerm,dyTerm]
  ring

theorem curvatureB {v : ℝ} (hv : 0 ≤ v) (y : ℝ) :
    0 ≤ eval (dy (dy termsB)) v y := by
  norm_num [termsB,eval,dt,dy,evalTerm,dtTerm,dyTerm]
  positivity

theorem centerB (v : ℝ) : eval termsB v 0 = Envelope.centerB v := by
  norm_num [termsB,eval,evalTerm,Envelope.centerB]
  ring

theorem baselineB {v : ℝ} (hv : 0 ≤ v) (y : ℝ) : eval termsB 0 y ≤ eval termsB v y := by
  norm_num [termsB,eval,evalTerm]
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem minimumB (y : ℝ) : eval termsB 0 0 ≤ eval termsB 0 y := by
  rw [← sub_nonneg]
  norm_num [termsB,eval,evalTerm]
  ring_nf
  positivity

theorem symmetricB (v y : ℝ) : eval termsB v (-y) = eval termsB v y := by
  norm_num [termsB,eval,evalTerm]

theorem wall_budgetB :
    eval termsB (Envelope.variance 0) 0 - eval termsB 0 0 <
      (9/10000 : ℝ)*(eval termsB 0 wall - eval termsB 0 0) := by
  norm_num [termsB,eval,evalTerm,Envelope.variance,wall]

end
end SpencerDiscrepancy.Heat
