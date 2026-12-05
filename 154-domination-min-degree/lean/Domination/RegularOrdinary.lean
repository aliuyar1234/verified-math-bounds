import Domination.RegularCover

namespace Domination

theorem regular_ordinary_good (r : Row) (G : SimpleGraph n) (D H : List (Fin n)) (hD : D.Nodup)
    (hmin : ∀ x, r.params.d ≤ degree G x) (k : Nat) (hk3 : 3 ≤ k) (hkd : k ≤ r.params.d)
    (hcap : k < r.params.d → ∀ x, covers G D x = true → whiteDegree G (white G D) x ≤ k+1)
    (block : RegularBlock G D H k)
    (h38 : (k,H.length) ≠ (3,8)) (h49 : (k,H.length) ≠ (4,9))
    (h411 : (k,H.length) ≠ (4,11)) (h412 : (k,H.length) ≠ (4,12)) :
    ∃ A, GoodMove r.params G D A := by
  obtain ⟨lo,hi⟩ := block.order_bounds (by omega)
  obtain ⟨C,hC,hcost,cover⟩ := block.ordinary_cover (by omega)
  have hc := (((head_certificates r).2 ⟨k,by omega⟩).2 hk3).2.2.2
    ⟨H.length,by change H.length < k*k+2; omega⟩ lo block.order_even h49
  have he : ¬(k=4 ∧ H.length=11) := fun h => h411 (Prod.ext h.1 h.2)
  change (if (k,H.length) = (3,8) ∨ (k,H.length) = (4,12) then _ else
    regularCost k H.length*r.params.T ≤ H.length*(r.params.w+(r.params.d-k)*r.params.stageRate k)) at hc
  simp only [h38,h412,or_self,↓reduceIte,regularCost,he] at hc
  refine ⟨support C,good_covered_block r G D H C hD hmin k hcap block.nonempty block.nodup
    block.closed hC (fun x hx => Nat.le_of_eq (block.regular x hx)) cover ?_⟩
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hcost) hc

end Domination
