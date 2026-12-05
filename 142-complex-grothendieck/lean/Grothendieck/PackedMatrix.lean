import Grothendieck.PackedFourier

namespace Grothendieck.Harmonic

def packVector (B : ℤ) {n : ℕ} (f : Fin n → ℤ) := pack B (List.ofFn f)

theorem packVector_eq (B : ℤ) {n : ℕ} (f : Fin n → ℤ) :
    packVector B f=∑ i, f i*B^i.val := by
  induction n with
  | zero => simp [packVector,pack]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    unfold packVector
    rw [List.ofFn_succ,pack]
    rw [show pack B (List.ofFn (fun i => f i.succ))=∑ i : Fin n, f i.succ*B^i.val from ih _]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

def matrixDigit {n I J : ℕ} (field : Fin I → Fin J → ℤ) (left : Fin n → Fin I → ℤ)
    (right : Fin J → ℤ) (u : Fin n) : ℤ := ∑ i, ∑ j, left u i*field i j*right j

def matrixWord (B : ℤ) {n I J : ℕ} (field : Fin I → Fin J → ℤ) (left : Fin n → Fin I → ℤ)
    (right : Fin J → ℤ) : ℤ :=
  ∑ j, (∑ i, packVector B (fun u => left u i)*field i j)*right j

theorem matrixWord_eq (B : ℤ) {n I J : ℕ} (field : Fin I → Fin J → ℤ)
    (left : Fin n → Fin I → ℤ) (right : Fin J → ℤ) :
    matrixWord B field left right=packVector B (matrixDigit field left right) := by
  simp only [matrixWord,packVector_eq,matrixDigit,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem matrixDigit_bound {n I J : ℕ} (field : Fin I → Fin J → ℤ) (left : Fin n → Fin I → ℤ)
    (right : Fin J → ℤ) (M : ℤ) (hf : ∀ i j, |field i j|≤M) (u : Fin n) :
    |matrixDigit field left right u|≤(∑ i, |left u i|)*M*(∑ j, |right j|) := by
  rw [Finset.sum_mul,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf i j) (abs_nonneg _)) (abs_nonneg _)

/-- A single matrix product over large integers certifies a whole column of
signed scalar products. The explicit digit bounds prevent carries between them. -/
theorem matrixWord_digit {B D : ℤ} (hB : 0<B) {n I J : ℕ} (field : Fin I → Fin J → ℤ)
    (left : Fin n → Fin I → ℤ) (right : Fin J → ℤ)
    (hb : ∀ u, 0≤matrixDigit field left right u+D ∧ matrixDigit field left right u+D<B) (u : Fin n) :
    getDigit B D (matrixWord B field left right+offset B D n) u.val=matrixDigit field left right u := by
  rw [matrixWord_eq,packVector]
  let f := matrixDigit field left right
  have hh (c : ℤ) (hc : c∈List.ofFn f) : 0≤c+D ∧ c+D<B := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact hb i
  have h := unpack B D hB (List.ofFn f) hh u.val (by simp)
  simpa only [List.length_ofFn,List.getElem_ofFn,f] using h

end Grothendieck.Harmonic
