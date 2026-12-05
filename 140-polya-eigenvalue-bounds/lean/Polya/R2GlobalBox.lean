import Polya.R2PhysicalMoments
import Polya.MomentBoxes
import Polya.FourthTrace
import Polya.Bernstein.D2.Model
import Polya.Bernstein.D3.Model
import Polya.Bernstein.D4.Model
import Polya.Bernstein.D5.Model
import Polya.Bernstein.D6.Model
import Polya.Bernstein.D7.Model
import Polya.Bernstein.D8.Model
import Polya.Bernstein.D9.Model
import Polya.Bernstein.D10.Model

noncomputable section
namespace Polya
open GramReplay Matrix MeasureTheory Finset

namespace EigenfunctionRealization
variable {n k : ℕ} {d : DirichletFourierData n k} {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G)

include s in
/-- The box for the fourth trace only needs the ordinary gradient contraction. -/
theorem r2_fourth_trace_box : 0 ≤ ((momentumSquare d.A)^2).trace.re ∧
    ((momentumSquare d.A)^2).trace.re ≤ k := by
  let B := momentumSquare d.A
  have herm : B.IsHermitian := by
    change (∑ j, d.A j^2).IsHermitian
    rw [Matrix.IsHermitian]
    simp [Matrix.conjTranspose_sum,Matrix.conjTranspose_pow,(d.hermitian _).eq]
  rw [hermitian_trace_square B herm]
  have contract (w : Fin k → ℂ) : ∑ j, ∑ i, ‖(d.A j *ᵥ w) i‖^2 ≤ ∑ i, ‖w i‖^2 := by
    apply (s.compressed_le_energy w).trans
    exact sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (d.coords.xle i)
  have column (i : Fin k) : ∑ j, ‖B j i‖^2 ≤ 1 := by
    let w : Fin k → ℂ := Pi.single i (1:ℂ)
    have h := matrix_B_squared d.A d.hermitian (fun _ => 1) (fun _ => zero_lt_one)
      (fun z => by simpa using contract z) w
    have hc := contract w
    simp only [one_mul] at h
    simpa [B,momentumSquare,w,Pi.single_apply,apply_ite] using h.trans hc
  exact ⟨sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _,
    (sum_le_sum (s:=univ) (fun i _ => column i)).trans_eq (by simp)⟩

end EigenfunctionRealization

namespace DirichletFourierData
variable {n k : ℕ} (d : DirichletFourierData n k)

private def modalEntry (v : Slot) := d.r2GlobalEntry (fun a x => (Legendre.mode a).eval x) v

def r2GlobalMode (D i : ℕ) : ℝ :=
  ((globalSlots D)[i]?.map d.modalEntry).getD 0

private def boxLayout (B : Basis) (D : ℕ) : Bool :=
  let slots := globalSlots D
  slots[B.mass]? == some ⟨0,0,0,false⟩ &&
  slots[B.cash]? == some ⟨3,0,0,false⟩ &&
  B.positive.all (fun i => slots[i]? == some ⟨1,0,0,true⟩ || slots[i]? == some ⟨2,0,0,false⟩) &&
  (List.range slots.length).all (fun i =>
    (slots[i]?.any fun v => decide (v.degree ≤ 12 ∧ v.second ≤ 12 ∧ (v.group ≤ 2 ∨ i = B.cash))))

private theorem physicalBox {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (s : EigenfunctionRealization d G) {B : Basis} {D : ℕ} (ok : boxLayout B D = true) :
    MomentBox B (d.r2GlobalMode D) d.normalizedMass 1 := by
  simp only [boxLayout,Bool.and_eq_true_iff,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨mass,cash⟩,pos⟩,bound⟩ := ok
  have unitPos : 0 ≤ d.r2MassPerState := by
    unfold r2MassPerState
    rw [d.normalization]
    exact div_nonneg (div_nonneg (by positivity) d.positive_volume.le) measureReal_nonneg
  have total : d.r2MassPerState * k = d.normalizedMass := by
    rw [r2MassPerState,normalizedMass,div_mul_eq_mul_div]
  refine ⟨?_,?_,?_,?_⟩
  · simp [r2GlobalMode,cash,modalEntry,r2GlobalEntry]
  · simpa [r2GlobalMode,mass,modalEntry,r2GlobalEntry,Legendre.mode,Coordinates.m] using total
  · intro i hc
    by_cases inRange : i < (globalSlots D).length
    · let v := (globalSlots D)[i]
      have look : (globalSlots D)[i]? = some v := List.getElem?_eq_getElem inRange
      have hv := bound i (List.mem_range.mpr inRange)
      simp only [look,Option.any_some,decide_eq_true_eq] at hv
      have hg := hv.2.2.resolve_right hc
      rw [r2GlobalMode,look,Option.map_some,Option.getD_some,← total]
      have scal (a : ℝ) (h : |a| ≤ k) : |d.r2MassPerState*a| ≤ d.r2MassPerState*k := by
        rw [abs_mul,abs_of_nonneg unitPos]
        exact mul_le_mul_of_nonneg_left h unitPos
      rcases (show v.group = 0 ∨ v.group = 1 ∨ v.group = 2 by omega) with g|g|g
      · simp only [modalEntry,r2GlobalEntry,g]
        apply scal
        unfold Coordinates.m
        exact (Finset.abs_sum_le_sum_abs ..).trans ((sum_le_sum (s:=univ) fun i _ =>
          Legendre.mode_bounded _ hv.1 ⟨d.coords.xpos i,d.coords.xle i⟩).trans_eq (by simp))
      · simp only [modalEntry,r2GlobalEntry,g]
        exact scal _ (s.transition_mode_bound _ _ hv.1 hv.2.1)
      · simp only [modalEntry,r2GlobalEntry,g]
        exact scal _ ((abs_of_nonneg s.r2_fourth_trace_box.1).trans_le s.r2_fourth_trace_box.2)
    · simp [r2GlobalMode,List.getElem?_eq_none (by omega : (globalSlots D).length ≤ i),
        ← total,mul_nonneg unitPos (Nat.cast_nonneg k)]
  · intro i hi
    have h := pos i hi
    simp only [Bool.or_eq_true,beq_iff_eq] at h
    rcases h with h|h
    · simp [r2GlobalMode,h,modalEntry,r2GlobalEntry,Legendre.mode]
      apply mul_nonneg unitPos
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro l _
      have hw : 0 ≤ d.coords.weight i l := by rw [d.coordinate_pairing]; positivity
      simpa using hw
    · simpa [r2GlobalMode,h,modalEntry,r2GlobalEntry] using
        mul_nonneg unitPos s.r2_fourth_trace_box.1

/-- The basis paired with the polynomial order of each R2 model. -/
def r2GlobalLayouts : List (Basis × ℕ) :=
  [(Bernstein.D2.model.globalBasis,5), (Bernstein.D3.model.globalBasis,3),
      (Bernstein.D4.model.globalBasis,3), (Bernstein.D5.model.globalBasis,3),
      (Bernstein.D6.model.globalBasis,3), (Bernstein.D7.model.globalBasis,3),
      (Bernstein.D8.model.globalBasis,3), (Bernstein.D9.model.globalBasis,3),
      (Bernstein.D10.model.globalBasis,3)]

/-- All nine global modal boxes, using the slot order of the stored programs. -/
theorem r2_global_boxes {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (s : EigenfunctionRealization d G) :
    ∀ p ∈ r2GlobalLayouts, MomentBox p.1 (d.r2GlobalMode p.2) d.normalizedMass 1 := by
  have checked : r2GlobalLayouts.all (fun p => boxLayout p.1 p.2) = true := by decide +kernel
  exact fun p hp => d.physicalBox s (List.all_eq_true.mp checked p hp)

end DirichletFourierData
end Polya
