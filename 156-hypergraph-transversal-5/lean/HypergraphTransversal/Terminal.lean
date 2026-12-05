import HypergraphTransversal.Lifting
import HypergraphTransversal.WeightLifts
import HypergraphTransversal.Certificates
import HypergraphTransversal.Elementary

namespace HypergraphTransversal

open Profiles

theorem elementary_degree_four : DegreeBound 5 4 1995 elementaryWeight :=
  lift_degree elementary4 19 114 elementaryWeight (by decide) (by decide)
    (by decide) elementary4_liftWeights elementary4_certificate elementary_degree_three

theorem elementary_degree_five : DegreeBound 5 5 1995 elementaryWeight :=
  lift_degree elementary5 1 76 elementaryWeight (by decide) (by decide)
    (by decide) elementary5_liftWeights elementary5_certificate elementary_degree_four

theorem five_degree_five (hBase : Deg4BaseFive) : DegreeBound 5 5 129675 fiveWeight :=
  lift_degree five5 7 5054 fiveWeight (by decide) (by decide)
    (by decide) five5_liftWeights five5_certificate (five_base_scaled hBase)

theorem six_degree_five (hBase : Deg4BaseSix) : DegreeBound 6 5 675108 sixWeight :=
  lift_degree six5 228 21432 sixWeight (by decide) (by decide)
    (by decide) six5_liftWeights six5_certificate (six_base_scaled hBase)

theorem six_degree_six (hBase : Deg4BaseSix) : DegreeBound 6 6 675108 sixWeight :=
  lift_degree six6 4 18240 sixWeight (by decide) (by decide)
    (by decide) six6_liftWeights six6_certificate (six_degree_five hBase)

end HypergraphTransversal
