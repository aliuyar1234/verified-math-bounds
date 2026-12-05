import Dobrowolski.GroupedBlocks
import Dobrowolski.OrdinaryProfile

namespace Dobrowolski

open Finset Matrix OrbitDescent

/-- Each column is specified inside its group. The occurrence counts are
sufficient to compare the actual arithmetic factors with the product of
the group Gram volumes, including groups formed from distinct nodes. -/
theorem grouped_profile {z : K} (hi : IsIntegral ℤ z) (hs : PowerSeparated (minpoly ℤ z))
    (ns : Finset ℕ) (hn : ∀ i ∈ ns, 0 < i) (m : ↥ns → ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ)
    (y : (q : ι) → Fin (a q) → ↥ns × ↥(conjugates z))
    (hc : ∀ v, ∑ q, (univ.filter (fun j => y q j=v)).card = m v.1)
    (hd : ∀ q p i j, y q i=y p j → q=p) :
    let N := ∑ q, a q
    (∏ i : ns, ∏ j : ns, (powerFactor z i.val j.val)^(m i*m j)) ≤ ∏ q,
      let B := jetBlock N (fun i => powerNode z (y q i).1 (y q i).2)
      (B.conjTranspose*B).det.re := by
  classical
  let N := ∑ q, a q
  obtain ⟨l,hl⟩ := multiplicity_schedule a
  have hc' (q : ι) : Fintype.card {v : Fin N // l v=q} = a q := (Fintype.card_subtype _).trans (hl q)
  let e (q : ι) := Fintype.orderIsoFinOfCardEq {v : Fin N // l v=q} (hc' q)
  let E : (Σ q, Fin (a q)) ≃ Fin N :=
    (Equiv.sigmaCongrRight (fun q => (e q).toEquiv)).trans (Equiv.sigmaFiberEquiv l)
  have he (q : ι) (i : Fin (a q)) : E ⟨q,i⟩=(e q i).val := rfl
  let v (i : Fin N) := y (E.symm i).1 (E.symm i).2
  have hv (q : ι) (i : Fin (a q)) : v (E ⟨q,i⟩)=y q i := by
    change (fun u : (Σ q, Fin (a q)) => y u.1 u.2) (E.symm (E ⟨q,i⟩)) = _
    rw [E.symm_apply_apply]
  have hc'' (t : ↥ns × ↥(conjugates z)) : (univ.filter (fun i => v i=t)).card = m t.1 := by
    calc _ = ∑ i, if v i=t then (1:ℕ) else 0 := (sum_boole (R := ℕ) _ _).symm
         _ = ∑ j : (Σ q, Fin (a q)), if y j.1 j.2=t then (1:ℕ) else 0 :=
           E.symm.sum_comp (fun j => if y j.1 j.2=t then (1:ℕ) else 0)
         _ = _ := by rw [Fintype.sum_sigma]; simpa only [sum_boole,Nat.cast_id] using hc t
  let g (t : ↥ns × ↥(conjugates z)) := powerNode z t.1 t.2
  let x (i : Fin N) := g (v i)
  have hdis (i j : Fin N) (hx : x i=x j) : l i=l j := by
    obtain ⟨⟨q,b⟩,rfl⟩ := E.surjective i
    obtain ⟨⟨p,c⟩,rfl⟩ := E.surjective j
    have hh := powerOrbit_injective hi hs ns hn hx
    change v (E ⟨q,b⟩)=v (E ⟨p,c⟩) at hh
    rw [hv,hv] at hh
    exact (e q b).prop.trans ((hd q p b c hh).trans (e p c).prop.symm)
  have hupper := confluent_grouped_upper x l hdis a e
  have hlower := powerOrbit_determinant hi hs ns hn m v hc''
  have ha : ‖(confluentMatrix x).det‖^2 = ∏ i : ns, ∏ j : ns, powerFactor z i.val j.val^(m i*m j) := by
    apply hlower.trans
    congr 1 with i
    congr 1 with j
    simp only [powerFactor,Subtype.ext_iff]
  rw [← ha]
  apply hupper.trans_eq
  apply prod_congr rfl
  intro q _
  have hx (j : Fin (a q)) : x (e q j).val=g (y q j) := by rw [← he]; exact congrArg g (hv q j)
  simp_rw [hx]
  rfl

end Dobrowolski
