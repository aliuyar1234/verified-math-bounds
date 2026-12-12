import ES7.BoardLogic

noncomputable section
namespace ES7.Board
variable (D : Board)

theorem noPred (c : Bool) (i j k r : ℕ)
    (g : decide (∀ x y : Fin 4, allowed i j x y →
       r ≤ (if c then x.val else y.val) → 4 ≤ (if c then x.val else y.val)) = true)
    (u : D.pred c i j k r) : False :=
  D.topI c i j (D.moveI c i j r 4 g u.1)

theorem backPred (c : Bool) (i j k r : ℕ) (g : decide (∀ x y : Fin 4, ¬ allowed i k x y) = true)
    (u : D.pred c i j k r) : False :=
  D.absent i k g (D.trans i j k u.1.1 u.2.1)

end ES7.Board
