import FugledeCyclic.LocalMatrix
import FugledeCyclic.Pairing

noncomputable section
namespace FugledeCyclic
open Matrix Finset
open scoped MatrixOrder ComplexOrder
variable {ι κ : Type} [Fintype ι] [Fintype κ] {m : ℕ} [NeZero m]

def selectRows (f : ι → ZMod m) : Matrix ι (ZMod m) ℂ :=
  Matrix.of fun i j => if f i = j then 1 else 0

def restrictedFourier (f : ι → ZMod m) (g : κ → ZMod m) : Matrix ι κ ℂ :=
  Matrix.of fun i j => charPair m (f i) (g j)

omit [NeZero m] in
theorem selection_bound (f : ι → ZMod m) {d : ℕ}
    (hd : ∀ x, (univ.filter (fun i => f i = x)).card ≤ d) :
    (selectRows f)ᴴ * selectRows f ≤ (d : ℂ) • (1 : Matrix (ZMod m) (ZMod m) ℂ) := by
  let c := fun x => (univ.filter (fun i => f i = x)).card
  rw [Matrix.le_iff]
  have he : (d : ℂ) • (1 : Matrix (ZMod m) (ZMod m) ℂ) - (selectRows f)ᴴ * selectRows f =
      Matrix.diagonal (fun x => (↑(d-c x) : ℂ)) := by
    ext x y
    rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.mul_apply,Matrix.diagonal_apply]
    by_cases h : x = y
    · subst y
      simp only [selectRows,Matrix.conjTranspose_apply,Matrix.of_apply,apply_ite star,
        star_one,star_zero,ite_mul,one_mul,zero_mul,ite_true,smul_eq_mul,mul_one,
        Nat.cast_sub (show c x ≤ d from hd x)]
      simp [c,← Finset.sum_filter,filter_filter]
    · have hzero (i : ι) : (selectRows f)ᴴ x i * selectRows f i y = 0 := by
        by_cases hi : f i = x
        · simp [selectRows,hi,h]
        · simp [selectRows,hi]
      rw [Finset.sum_eq_zero (fun i _ => hzero i)]
      simp [h]
  rw [he]
  exact Matrix.PosSemidef.diagonal (fun i => Nat.cast_nonneg _)

theorem restricted_bound [DecidableEq κ] (f : ι → ZMod m) (g : κ → ZMod m)
    (hg : Function.Injective g) {d : ℕ}
    (hd : ∀ x, (univ.filter (fun i => f i = x)).card ≤ d) :
    (restrictedFourier f g)ᴴ * restrictedFourier f g ≤
      (↑(d*m) : ℂ) • (1 : Matrix κ κ ℂ) := by
  let H := restrictedFourier id g
  have he : restrictedFourier f g = selectRows f * H := by
    ext i j
    simp [selectRows,H,restrictedFourier,Matrix.mul_apply,ite_mul]
  have hh : Hᴴ * H = (m : ℂ) • (1 : Matrix κ κ ℂ) := by
    ext i j
    rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply]
    have hf (x : ZMod m) : Hᴴ i x * H x j = charPair m x (g j-g i) := by
      simp [H,restrictedFourier,charPair_sub,mul_comm]
    simp only [hf]
    by_cases hij : i = j
    · subst j; simp [ZMod.card]
    · rw [charPair_sum _ (sub_ne_zero.mpr (hg.ne (Ne.symm hij)))]
      simp [hij]
  have hl := psd_le_congr (selection_bound f hd) H
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hh,smul_smul] at hl
  rw [he,Matrix.conjTranspose_mul,Nat.cast_mul]
  simpa only [Matrix.mul_assoc] using hl

theorem strict_gram [DecidableEq κ] (W : Matrix ι κ ℂ) {d k : ℕ} (hdk : d < k)
    (hd : Wᴴ * W ≤ (d : ℂ) • (1 : Matrix κ κ ℂ))
    (Y : Matrix ι ι ℂ) (hy : W * Wᴴ * Y = (k : ℂ) • Y) : Y = 0 := by
  have hpos : (0 : ℂ) < ((k-d : ℕ) : ℂ) := Nat.cast_pos.mpr (by omega)
  have hp := (Matrix.PosDef.one.smul hpos).add_posSemidef (Matrix.le_iff.mp hd)
  rw [← add_sub_assoc,← add_smul, Nat.cast_sub hdk.le,sub_add_cancel] at hp
  obtain ⟨U,hu⟩ := hp.isUnit.exists_left_inv
  have hz : ((k : ℂ) • (1 : Matrix κ κ ℂ) - Wᴴ * W) * (Wᴴ * Y) = 0 := by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul, Matrix.mul_assoc Wᴴ W,
      ← Matrix.mul_assoc W Wᴴ,hy,Matrix.mul_smul,sub_self]
  have hh' := congrArg (U * ·) hz
  rw [← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_zero] at hh'
  rw [Matrix.mul_assoc,hh',Matrix.mul_zero] at hy
  exact (smul_eq_zero.mp hy.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))

end FugledeCyclic
