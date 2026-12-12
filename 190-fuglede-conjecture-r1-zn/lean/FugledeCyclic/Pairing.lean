import FugledeCyclic.Defs

noncomputable section
namespace FugledeCyclic
open Finset Matrix
open scoped Matrix ComplexConjugate
variable {N : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem charPair_std (x y : ZMod N) : charPair N x y = ZMod.stdAddChar (x * y) := by
  exact (ZMod.toCircle_apply (x*y)).symm

omit [NeZero N] in
theorem charPair_comm (x y : ZMod N) : charPair N x y = charPair N y x := by
  simp only [charPair, mul_comm x y]

@[simp] theorem charPair_zero (x : ZMod N) : charPair N x 0 = 1 := by
  simp [charPair_std]

theorem charPair_add (x y z : ZMod N) :
    charPair N x (y + z) = charPair N x y * charPair N x z := by
  simp only [charPair_std, mul_add, AddChar.map_add_eq_mul]

theorem charPair_sub (x y z : ZMod N) :
    charPair N x (y - z) = charPair N x y * star (charPair N x z) := by
  simp only [sub_eq_add_neg, charPair_std, mul_add, AddChar.map_add_eq_mul, mul_neg,
    AddChar.map_neg_eq_conj, Complex.star_def]

theorem charPair_sum (y : ZMod N) (hy : y ≠ 0) : ∑ x, charPair N x y = 0 := by
  simp only [charPair_std, mul_comm _ y]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hy)

def fourierMatrix (A B : Finset (ZMod N)) : Matrix A B ℂ :=
  Matrix.of fun a b => charPair N a b

theorem colGram (A B : Finset (ZMod N)) (b c : B) :
    ((fourierMatrix A B)ᴴ * fourierMatrix A B) b c =
      ∑ a ∈ A, charPair N a (c.val - b.val) := by
  rw [Matrix.mul_apply, ← Finset.sum_coe_sort A]
  refine Finset.sum_congr rfl fun a _ => ?_
  ·
    simp [fourierMatrix, charPair_sub, mul_comm]

theorem rowGram (A B : Finset (ZMod N)) (a c : A) :
    (fourierMatrix A B * (fourierMatrix A B)ᴴ) a c =
      ∑ b ∈ B, charPair N b (a.val - c.val) := by
  rw [Matrix.mul_apply, ← Finset.sum_coe_sort B]
  refine Finset.sum_congr rfl fun b _ => ?_
  ·
    rw [charPair_sub, charPair_comm b.val a.val, charPair_comm b.val c.val]
    rfl

theorem IsSpectralPair.gram (h : IsSpectralPair N A B) :
    (fourierMatrix A B)ᴴ * fourierMatrix A B = (A.card : ℂ) • (1 : Matrix B B ℂ) := by
  ext b c
  rw [colGram, Matrix.smul_apply, Matrix.one_apply]
  by_cases he : b = c
  · subst c; simp
  · rw [h.2.2 _ c.property _ b.property (fun e => he (Subtype.ext e.symm))]
    simp [he]

theorem gram_comm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : Matrix ι κ ℂ) (hc : Fintype.card ι = Fintype.card κ) {k : ℂ} (hk : k ≠ 0) :
    Hᴴ * H = k • (1 : Matrix κ κ ℂ) ↔ H * Hᴴ = k • (1 : Matrix ι ι ℂ) := by
  have he := Matrix.mul_eq_one_comm_of_card_eq κ ι ℂ (A := k⁻¹ • Hᴴ) (B := H) hc.symm
  rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_eq_iff₀ hk, inv_smul_eq_iff₀ hk] at he
  exact he

theorem IsSpectralPair.symm (h : IsSpectralPair N A B) : IsSpectralPair N B A := by
  have hpos := card_pos.mpr h.1
  have hr := (gram_comm (fourierMatrix A B) (by simpa using h.2.1)
    (k := (A.card : ℂ)) (Nat.cast_ne_zero.mpr hpos.ne')).mp h.gram
  refine ⟨card_pos.mp (h.2.1 ▸ hpos), h.2.1.symm, ?_⟩
  intro a ha c hc hne
  have ne : (⟨a,ha⟩ : A) ≠ ⟨c,hc⟩ := fun e => hne (congrArg Subtype.val e)
  rw [← rowGram A B ⟨a,ha⟩ ⟨c,hc⟩, hr, Matrix.smul_apply, Matrix.one_apply]
  simp [ne]

theorem isSpectralPair_comm : IsSpectralPair N A B ↔ IsSpectralPair N B A :=
  ⟨IsSpectralPair.symm, IsSpectralPair.symm⟩

end FugledeCyclic
