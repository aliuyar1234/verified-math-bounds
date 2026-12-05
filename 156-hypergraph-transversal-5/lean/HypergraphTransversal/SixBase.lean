import HypergraphTransversal.Components
import HypergraphTransversal.SixSource

namespace HypergraphTransversal

theorem deg4BaseSix_of_henningYeo2025 (published : HenningYeo2025Theorem2) : Deg4BaseSix := by
  change DegreeBound 6 4 252 Six.weight
  apply degreeBound_of_connected Six.weight (by decide) Six.weight_mono
  intro n H hu hd _ hc
  exact six_connected_of_henningYeo2025 published H hu hd hc

end HypergraphTransversal
