import MinimumOverlap.RowEvaluation

namespace MinimumOverlap.Certificate.Forms.CutPacking
open MinimumOverlap.Certificate.Dual
open GramRows

private theorem next_place (j : ℕ) : Packed.place (j+1) = Packed.radix*Packed.place j := by
  simp [Packed.place,Packed.radix,Nat.shiftLeft_eq,Nat.mul_add,pow_add,Nat.mul_comm]

private theorem eval_wide (w n p : ℕ) :
    widen w (Packed.radix:ℤ) n p = ∑ j : Fin n, digit w p j * (Packed.place j:ℤ) := by
  induction n generalizing p with
  | zero => simp [widen]
  | succ n ih =>
    rw [widen,Fin.sum_univ_succ,ih,Finset.mul_sum]
    simp only [Fin.val_zero,Fin.val_succ,next_place,Nat.cast_mul,show Packed.place 0=1 by rfl,Nat.cast_one,mul_one]
    rw [show digit w p 0 = limb w p by simp [digit]]
    congr 1; apply Finset.sum_congr rfl; intro j _
    have eq : digit w (p / 2^w) j = digit w p (j.val+1) := by
      simp [digit,Nat.div_div_eq_div_mul,Nat.mul_add,pow_add,Nat.mul_comm]
    rw [eq]; ring

private theorem unique_row (n : ℕ) (f : ℕ → ℤ)
    (hb : ∀ j<n, (f j).natAbs < Packed.radix)
    (hs : (∑ j : Fin n, f j * (Packed.place j:ℤ))=0) (j : ℕ) (hj : j<n) : f j=0 := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hs
    simp only [Fin.val_zero,Fin.val_succ,next_place,Nat.cast_mul,show Packed.place 0=1 by rfl,Nat.cast_one,mul_one,
      show ∀ a b : ℤ, a*((Packed.radix:ℤ)*b)=(Packed.radix:ℤ)*(a*b) by intros; ring,← Finset.mul_sum] at hs
    have div : (Packed.radix:ℤ) ∣ f 0 := ⟨-∑ j : Fin n, f (j.val+1)*(Packed.place j:ℤ),by linarith⟩
    have z : f 0=0 := by
      by_contra h
      have nd := Int.natAbs_dvd_natAbs.mpr div
      have hpos := Int.natAbs_pos.mpr h
      have L := Nat.le_of_dvd hpos nd
      simp only [Int.natAbs_natCast] at L
      exact (not_lt_of_ge L) (hb 0 (by omega))
    cases j with
    | zero => exact z
    | succ k =>
      rw [z,zero_add,mul_eq_zero] at hs
      exact ih (fun i => f (i+1)) (fun i _ => hb _ (by omega)) (hs.resolve_left (by decide +kernel)) k (by omega)

private theorem limb_abs (w p j : ℕ) : (digit w p j).natAbs ≤ 2^w := by
  unfold digit limb
  have H := Nat.mod_lt (p / 2^(w*j)) (show 0<2^w by positivity)
  omega

def packedMatch (s : Stats) (n w p scale : ℕ) : Bool :=
  s.fits && decide (s.budget + scale * 2^w < Packed.radix) &&
    (s.code == (scale:ℤ)*widen w (Packed.radix:ℤ) n p)

theorem packed_match_sound {n w p scale : ℕ} {s : Stats} {f : ℕ → ℤ} (h : Denotes n s f)
    (hc : packedMatch s n w p scale = true) (j : Fin n) : f j = (scale:ℤ)*digit w p j := by
  simp only [packedMatch,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨bd,eq⟩ := h hc.1.1
  let g (j : ℕ) := f j-(scale:ℤ)*digit w p j
  have B (j : ℕ) (hj : j<n) : (g j).natAbs < Packed.radix := by
    refine (Int.natAbs_sub_le ..).trans_lt ((Nat.add_le_add (bd ⟨j,hj⟩) ?_).trans_lt hc.1.2)
    simpa [Int.natAbs_mul] using Nat.mul_le_mul_left scale (limb_abs w p j)
  have base := hc.2
  rw [eq,eval_wide] at base
  have G : (∑ j : Fin n, g j*(Packed.place j:ℤ))=0 := by
    simp only [g,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,mul_assoc] at base ⊢
    linarith only [base]
  exact sub_eq_zero.mp (unique_row n g B G j j.isLt)

end MinimumOverlap.Certificate.Forms.CutPacking
