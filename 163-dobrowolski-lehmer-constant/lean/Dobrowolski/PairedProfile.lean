import Dobrowolski.PairLayout
import Dobrowolski.PairBounds

namespace Dobrowolski

open Finset Matrix Polynomial Real OrbitDescent PairLayout
open scoped ComplexConjugate ComplexOrder

set_option maxHeartbeats 1200000 in
/-- Apply the merged and single estimates in one partition of the actual
powered polynomial determinant. Every exterior label contributes its own
correction and every original label contributes its ordinary logarithmic cost. -/
theorem paired_profile {z : K} (hi : IsIntegral ℤ z) (hs : PowerSeparated (minpoly ℤ z))
    (ns : Finset ℕ) (hn : ∀ i ∈ ns, 0 < i) (m : ↥ns → ℕ)
    (p : Pairing (↥ns × ↥(conjugates z))) (hm : ∀ u, p.outside u → m (p.flip u).1=m u.1)
    (hN : 0 < ∑ u : ↥ns × ↥(conjugates z), m u.1)
    (hnz : ∀ u : ↥ns × ↥(conjugates z), powerNode z u.1 u.2 ≠ 0)
    (he : ∀ u : p.Exterior, 1 < ‖powerNode z u.val.1 u.val.2‖ ∧
      powerNode z (p.flip u.val).1 (p.flip u.val).2 = (conj (powerNode z u.val.1 u.val.2))⁻¹) :
    let N := ∑ u : ↥ns × ↥(conjugates z), m u.1
    let x (u : ↥ns × ↥(conjugates z)) := powerNode z u.1 u.2
    (∑ i : ns, ∑ j : ns, ((m i*m j:ℕ):ℝ)*log (powerFactor z i j)) ≤
      (∑ u, ordinaryLogCost N (m u.1) (x u)) + ∑ u : p.Exterior, pairLogCost N (m u.val.1) (x u.val) := by
  classical
  let α := ↥ns × ↥(conjugates z)
  let r (u : α) := m u.1
  let x (u : α) := powerNode z u.1 u.2
  let N := ∑ u : α, r u
  let oc (u : α) := ordinaryLogCost N (r u) (x u)
  let pc (a : p.Exterior) := pairLogCost N (r a.val) (x a.val)
  let cost : p.Groups → ℝ := Sum.elim (fun a => oc a.val+oc (p.flip a.val)+pc a) (fun u => oc u.val)
  have heN : (∑ q : p.Groups, p.size r q)=N := p.total r hm
  let y (q : p.Groups) (i : Fin (p.size r q)) : α := p.split (p.slot r q i)
  have ha := grouped_profile hi hs ns hn m (p.size r) y (p.counts r hm) (p.distinct r)
  dsimp only at ha
  rw [heN] at ha
  have hsize (q : p.Groups) : p.size r q ≤ N :=
    (single_le_sum (f := p.size r) (fun _ _ => Nat.zero_le _) (mem_univ q)).trans_eq heN
  let B (q : p.Groups) := jetBlock N (fun i => x (y q i))
  have hcost (q : p.Groups) : ((B q).conjTranspose*B q).det.re ≤ exp (cost q) := by
    rcases q with a | u
    · have hnode : (fun i => x (y (.inl a) i)) = pairNodes (r a.val) (x a.val) ((conj (x a.val))⁻¹) := by
        funext i
        by_cases h : i.val < r a.val
        · simp only [y,Pairing.slot,ite_eq_left h,pairNodes]; rfl
        · simp only [y,Pairing.slot,ite_eq_right h,pairNodes]
          exact (he a).2
      have hh := paired_jet_exp hN (hsize (.inl a)) (he a).1
      dsimp only [B]
      rw [hnode]
      dsimp only [cost,Sum.elim_inl,oc,pc]
      change _ ≤ exp (ordinaryLogCost N (m a.val.1) (x a.val) +
        ordinaryLogCost N (m (p.flip a.val).1) (powerNode z (p.flip a.val).1 (p.flip a.val).2) + _)
      rwa [hm _ a.prop,(he a).2]
    · let A := jetBlock N (fun _ : Fin (r u.val) => x u.val)
      change (A.conjTranspose*A).det.re ≤ exp (ordinaryLogCost N (r u.val) (x u.val))
      exact single_jet_exp (N := N) (r := r u.val) hN (hsize (.inr u)) (hnz u.val)
  have hsum : ∑ q : p.Groups, cost q = (∑ u, oc u)+∑ a : p.Exterior, pc a := by
    rw [← p.split.sum_comp oc,Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [cost,Sum.elim_inl,Sum.elim_inr,Fintype.sum_sum_type,sum_add_distrib]
    change _ = (∑ a : p.Exterior, oc a.val)+
      ((∑ a : p.Exterior, oc (p.flip a.val))+(∑ u : p.Single, oc u.val)) + ∑ a : p.Exterior, pc a
    abel
  have hpos (i j : ↥ns) : 0 < powerFactor z i j :=
    zero_lt_one.trans_le (powerFactor_ge_one hi hs (hn _ i.prop) (hn _ j.prop))
  have HH := ha.trans (prod_le_prod₀ (s := (univ : Finset p.Groups)) (fun q _ => by
    exact (posSemidef_conjTranspose_mul_self (B q)).det_nonneg.1) (fun q _ => hcost q))
  rw [← Real.exp_sum,hsum] at HH
  have hlog := log_le_log (prod_pos (fun i _ => prod_pos (fun j _ => pow_pos (hpos i j) _))) HH
  rw [log_exp,Real.log_prod (fun i _ => (prod_pos (fun j _ => pow_pos (hpos i j) _)).ne')] at hlog
  simp_rw [Real.log_prod (fun j _ => (pow_pos (hpos _ j) _).ne'),log_pow] at hlog
  exact hlog

end Dobrowolski
