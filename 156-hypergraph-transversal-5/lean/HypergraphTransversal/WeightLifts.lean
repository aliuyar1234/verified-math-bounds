import HypergraphTransversal.Weights
import HypergraphTransversal.LiftData

namespace HypergraphTransversal

private theorem finite_weights (r : Profiles.Row) (c p : Nat) (w : Nat → Nat)
    (hz : w 0 = 0) (ht : w r.D = r.weight*c)
    (hm : ∀ i j : Fin (r.D+1), i.val ≤ j.val →
      w i + (r.step*c)*(j.val-i.val) + (p-r.step*c)*(j.val-i.val) ≤
      w j + (if i.val < j.val ∧ j.val = r.D then p-r.step*c else 0))
    (hpay : 2*(r.denom*c) ≤ 2*(w r.D+(r.step*c)*(r.D*(r.k-1))) +
      (r.D*(r.k-1)+2-r.t)*(p-r.step*c)) : LiftWeights r c p w := by
  refine ⟨hz,ht,?_,hpay⟩
  intro i j hij hj
  exact hm ⟨i,by omega⟩ ⟨j,by omega⟩ hij

theorem elementary4_liftWeights : LiftWeights ⟨5,4,14,105,37,4⟩ 19 114 elementaryWeight :=
  finite_weights _ _ _ _ rfl rfl (by decide) (by decide)

theorem elementary5_liftWeights : LiftWeights ⟨5,5,18,1995,763,60⟩ 1 76 elementaryWeight :=
  finite_weights _ _ _ _ rfl rfl (by decide) (by decide)

theorem five5_liftWeights : LiftWeights ⟨5,5,18,18525,6983,561⟩ 7 5054 fiveWeight :=
  finite_weights _ _ _ _ rfl rfl (by decide) (by decide)

theorem six5_liftWeights : LiftWeights ⟨6,5,22,2961,926,80⟩ 228 21432 sixWeight :=
  finite_weights _ _ _ _ rfl rfl (by decide) (by decide)

theorem six6_liftWeights : LiftWeights ⟨6,6,27,168777,56452,3670⟩ 4 18240 sixWeight :=
  finite_weights _ _ _ _ rfl rfl (by decide) (by decide)

end HypergraphTransversal
