import MinimumOverlap.Dual.Linear
import MinimumOverlap.Clique
import MinimumOverlap.Matrix

namespace MinimumOverlap.Certificate.Forms
open MinimumOverlap.Certificate.Dual

/-- Products of two integer linear forms on the augmented grid vector. -/
structure Product where
  weight : ℤ
  left : Terms
  right : Terms

abbrev Form := List Product

def value (p : Form) (x : ℕ → ℝ) : ℝ :=
  (p.map fun t => (t.weight:ℝ) * t.left.eval x * t.right.eval x).sum

def entry (p : Form) (i j : ℕ) : ℤ :=
  (p.map fun t => t.weight * t.left.coeff i * t.right.coeff j).sum

def supported (p : Form) (n : ℕ) : Prop := ∀ t ∈ p, t.left.fits n ∧ t.right.fits n

private theorem expansion (p : Form) (n : ℕ) (hp : supported p n) (x : ℕ → ℝ) :
    value p x = ∑ i : Fin n, ∑ j : Fin n, (entry p i j:ℝ)*x i*x j := by
  induction p with
  | nil => simp [value,entry]
  | cons t ts ih =>
    have ht := hp t List.mem_cons_self
    have H := ih (fun s hs => hp s (List.mem_cons_of_mem _ hs))
    simp only [value,entry,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,add_mul,
      Finset.sum_add_distrib] at H ⊢
    rw [H]; congr 1
    rw [Terms.eval_coeff _ n ht.1,Terms.eval_coeff _ n ht.2]
    simp only [Finset.mul_sum,Finset.sum_mul]; apply Finset.sum_comm.trans
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

@[simp] theorem value_append (p q : Form) (x : ℕ → ℝ) : value (p++q) x = value p x + value q x := by simp [value]
@[simp] theorem entry_append (p q : Form) (i j : ℕ) : entry (p++q) i j = entry p i j + entry q i j := by simp [entry]

/-- Equality of the symmetric coefficients identifies a symbolic quadratic with
the kernel-checked Gram matrix at every real augmented vector. -/
theorem nonneg_of_matrix {n : ℕ} (p : Form) (A : Matrix (Fin n) (Fin n) ℤ) (w : ℤ)
    (hw : 0 ≤ w) (hA : (toReal A).PosSemidef) (hp : supported p n)
    (he : ∀ i j : Fin n, entry p i j + entry p j i = w*(A i j + A j i)) (x : ℕ → ℝ) :
    0 ≤ value p x := by
  have quad (B : Fin n → Fin n → ℝ) :
      (∑ i : Fin n, ∑ j : Fin n, (B i j + B j i)*x i*x j) = 2*∑ i : Fin n, ∑ j : Fin n, B i j*x i*x j := by
    simp only [add_mul,Finset.sum_add_distrib]
    have flip : (∑ i : Fin n, ∑ j : Fin n, B j i*x i*x j) = ∑ i : Fin n, ∑ j : Fin n, B i j*x i*x j := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    rw [flip]; ring
  have H (i j : Fin n) : (entry p i j:ℝ)+entry p j i = w*((A i j:ℝ)+A j i) := by exact_mod_cast he i j
  have arr := hA.dotProduct_mulVec_nonneg (fun i => x i.val)
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,toReal,Pi.star_apply,star_trivial] at arr
  have pos : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (A i j:ℝ)*x i*x j := by
    convert arr using 1; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  have eq := quad (fun i j => (entry p i j:ℝ)); simp_rw [H,mul_assoc] at eq
  have QA := quad (fun i j => (A i j:ℝ)); simp only [mul_assoc] at QA
  simp_rw [← Finset.mul_sum] at eq
  rw [QA] at eq
  rw [expansion p n hp]
  have w0 : 0 ≤ (w:ℝ) := by exact_mod_cast hw
  simp only [mul_assoc] at pos ⊢
  nlinarith only [eq,mul_nonneg w0 pos]

end MinimumOverlap.Certificate.Forms
