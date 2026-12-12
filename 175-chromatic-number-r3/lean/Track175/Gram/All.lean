module

public import Track175.Gram.Group00
public import Track175.Gram.Group01
public import Track175.Gram.Group02
public import Track175.Gram.Group03
public import Track175.Gram.Group04
public import Track175.Gram.Group05
public import Track175.Gram.Group06
public import Track175.Gram.Group07
public import Track175.Gram.Group08
public import Track175.Gram.Group09
public import Track175.Gram.Group10
public import Track175.Gram.Group11
public import Track175.Gram.Group12
public import Track175.Gram.Group13
@[expose] public section

namespace Track175.Gram
open Elimination

def multipliers : List (ℕ × Rows) :=
  group000 ++
  group010 ++
  group020 ++
  group030 ++
  group040 ++
  group050 ++
  group060 ++
  group070 ++
  group080 ++
  group090 ++
  group100 ++
  group110 ++
  group120 ++
  group130

theorem all_checked : multipliers.all (fun q => check q.1 1 q.2) = true := by
  simp only [multipliers, List.all_append, checked000, checked010, checked020, checked030, checked040, checked050, checked060, checked070, checked080, checked090, checked100, checked110, checked120, checked130, Bool.and_true]

theorem multipliers_psd : multipliers.length = 139 ∧ ∀ q ∈ multipliers, PSD q.2 := by
  refine ⟨by decide +kernel, fun q h => ?_⟩
  exact check_correct (by decide : (0 : ℤ) < 1) (List.all_eq_true.mp all_checked q h)

end Track175.Gram
