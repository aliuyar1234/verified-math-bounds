import DiffBases.GridPolynomial
import DiffBases.KernelCatalog
import DiffBases.OverlapKernelChecks
import DiffBases.OverlapKernelParameters
import DiffBases.SupportKernelChecks
import DiffBases.SupportKernelParameters

namespace DiffBases.KernelGrid.Data

deriving instance DecidableEq for IntervalCheck

private def passed (b : Entry) := b.2.all (fun t ↦ t.passes b.1) && b.2.all (fun t ↦ t.parameters b.1)

private theorem entry_sound {b : Entry} (h : passed b = true) {t : IntervalCheck} (ht : t ∈ b.2) {x : ℝ}
    (hl : (t.left:ℝ) ≤ b.1.grid*x) (hr : (b.1.grid:ℝ)*x ≤ t.right) : (t.level:ℝ) ≤ b.1.value x := by
  simp only [passed,Bool.and_eq_true,List.all_eq_true] at h
  exact IntervalCheck.sound (h.1 _ ht) (h.2 _ ht) hl hr

private theorem overlap_passed : overlapFamily.all passed = true := by
  simp only [overlapFamily, List.all_cons,List.all_nil,passed,
    overlap1_nodes,overlap1_parameters, overlap2_nodes,overlap2_parameters, overlap3_nodes,overlap3_parameters,
    overlap4_nodes,overlap4_parameters, overlap5_nodes,overlap5_parameters, overlap6_nodes,overlap6_parameters,
    Bool.and_self]

private theorem support_passed : supportFamily.all passed = true := by
  simp only [supportFamily, List.all_cons,List.all_nil,passed,
    support00_nodes,support00_parameters, support01_nodes,support01_parameters, support02_nodes,support02_parameters,
    support03_nodes,support03_parameters, support04_nodes,support04_parameters, support05_nodes,support05_parameters,
    support06_nodes,support06_parameters, support07_nodes,support07_parameters, support08_nodes,support08_parameters,
    support09_nodes,support09_parameters, support10_nodes,support10_parameters, support11_nodes,support11_parameters,
    support12_nodes,support12_parameters, support13_nodes,support13_parameters, support14_nodes,support14_parameters,
    support15_nodes,support15_parameters, support16_nodes,support16_parameters, support17_nodes,support17_parameters,
    support18_nodes,support18_parameters, support19_nodes,support19_parameters, support20_nodes,support20_parameters,
    support21_nodes,support21_parameters, support22_nodes,support22_parameters, support23_nodes,support23_parameters,
    support24_nodes,support24_parameters,
    Bool.and_self]

private def first (b : Entry) := b.2.headD ⟨0,0,0,0⟩
private def second (b : Entry) := b.2[1]?.getD ⟨0,0,0,0⟩

private theorem support_shape : ∀ j : Fin 25, let b := supportAt j
    b.1.grid = 2000 ∧ first b ∈ b.2 ∧ (first b).level = 0 ∧
    (first b).left = -((j.val:ℤ)+1)*40-2 ∧ (first b).right = 2000-(j.val:ℤ)*40+2 := by decide +kernel

theorem support_terms_valid (j : Fin 25) : ∀ v ∈ (supportAt j).1.modes, v.term.valid = true := by
  have hp := List.all_eq_true.mp support_passed _ (List.getElem_mem (l:=supportFamily) (n:=j.val) (by exact j.isLt))
  change passed (supportAt j) = true at hp
  simp only [passed,Bool.and_eq_true,List.all_eq_true] at hp
  have H := hp.2 _ (support_shape j).2.1
  simp only [IntervalCheck.parameters,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at H
  exact fun v hv ↦ (H.1.2 v hv).1

theorem support_nonnegative (j : Fin 25) {x : ℝ}
    (hl : -((j.val:ℝ)+1)*40-2 ≤ 2000*x) (hr : 2000*x ≤ 2000-(j.val:ℝ)*40+2) :
    0 ≤ (supportAt j).1.value x := by
  obtain ⟨hG,hm,h0,hL,hR⟩ := support_shape j
  have hp := List.all_eq_true.mp support_passed _ (List.getElem_mem (l:=supportFamily) (n:=j.val) (by exact j.isLt))
  have H := entry_sound (b:=supportAt j) hp hm (x:=x)
  rw [hG,h0,hL,hR] at H
  push_cast at H
  exact H hl hr

private theorem overlap_shape : ∀ j : Fin 6, let b := overlapAt j
    b.1.grid = 1000 ∧ first b ∈ b.2 ∧ (first b).level = 0 ∧
    (first b).left = -1201 ∧ (first b).right = 1201 ∧
    second b ∈ b.2 ∧ (second b).level = 1 ∧ (second b).left = 383 ∧ (second b).right = 1015 ∧
    b.1.modes.all (fun m ↦ m.s == 0) = true := by decide +kernel

private theorem even_value (p : Polynomial) (h : p.modes.all (fun m ↦ m.s == 0) = true) (x : ℝ) :
    p.value |x| = p.value x := by
  have ht (v : Mode) (hv : v ∈ p.modes) : v.term.value |x| = v.term.value x := by
    have H := beq_iff_eq.mp (List.all_eq_true.mp h v hv)
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · simp [KernelTerm.value,Mode.term,H,abs_of_nonpos hx]
  unfold Polynomial.value kernelValue
  simp only [List.map_map,Function.comp_def]
  rw [List.map_congr_left ht]

theorem overlap_nonnegative (j : Fin 6) {x : ℝ} (hx : |x| ≤ 1201/1000) :
    0 ≤ (overlapAt j).1.value x := by
  obtain ⟨hG,hm,h0,hL,hR,_⟩ := overlap_shape j
  have hp := List.all_eq_true.mp overlap_passed _ (List.getElem_mem (l:=overlapFamily) (n:=j.val) (by exact j.isLt))
  have H := entry_sound (b:=overlapAt j) hp hm (x:=x)
  rw [hG,h0,hL,hR] at H
  push_cast at H
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  exact H (by linarith) (by linarith)

theorem overlap_majorizes (j : Fin 6) {x : ℝ} (hl : 383/1000 ≤ |x|) (hr : |x| ≤ 1015/1000) :
    1 ≤ (overlapAt j).1.value x := by
  obtain ⟨hG,_,_,_,_,hm,h1,hL,hR,hev⟩ := overlap_shape j
  have hp := List.all_eq_true.mp overlap_passed _ (List.getElem_mem (l:=overlapFamily) (n:=j.val) (by exact j.isLt))
  have H := entry_sound (b:=overlapAt j) hp hm (x:=|x|)
  rw [hG,h1,hL,hR,even_value _ hev] at H
  push_cast at H
  exact H (by linarith) (by linarith)

end DiffBases.KernelGrid.Data
