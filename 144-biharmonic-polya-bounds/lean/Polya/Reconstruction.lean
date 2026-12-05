import Polya.CellGeometry

namespace Polya.Dual

def component (q : Powers) (p : Fin 5) : Int :=
  match p.val with
  | 0 => q.c0 | 1 => q.c1 | 2 => q.c2 | 3 => q.c3 | _ => q.c4

def evalPower (q : Powers) (r : ℝ) : ℝ :=
  ∑ p : Fin 5, (component q p : ℝ)*r^p.val

private theorem controls_pair (q : Powers) (n d k h : ℕ) :
    (pairing q (weightsAt n d k h):ℝ) =
    ∑ p : Fin 5, (component q p:ℝ)*(control n d k h p:ℝ) := by
  simp [Fin.sum_univ_succ,component,pairing,weightsAt]
  ring

theorem quartic_pair_reconstructs (q : Powers) (n d k : ℕ) (hd : 0 < d) (u : ℝ) :
    ∑ h : Fin 5, Polya.bern 4 h u * (pairing q (weightsAt n d k h):ℝ) =
    24*(d:ℝ)^4*evalPower q (((k:ℝ)+u)*n/d) := by
  simp_rw [controls_pair,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold evalPower
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  calc
    _ = (component q p:ℝ)*∑ h : Fin 5, Polya.bern 4 h u * (control n d k h p:ℝ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ = _ := by
      rw [← control_reconstructs n d k (by omega : p.val ≤ 4) hd u]; ring

/-- Per-label reconstruction of the actual checked degree-five integer
envelope, including the independent homogeneous correction at every control. -/
theorem cell_entry_reconstructs (L R : Poly) (adj : Fin 6 → Poly) (n d k j : ℕ)
    (hd : 0 < d) (u : ℝ) :
    let r := ((k:ℝ)+u)*n/d
    (∑ h : Fin 6, Polya.bern 5 h u * (entryAt L R (adj h) n d k h j : ℝ)) =
    120*(d:ℝ)^4*((1-u)*evalPower (atLabel j L.toList) r +
      u*evalPower (atLabel j R.toList) r +
      ∑ h : Fin 6, Polya.bern 5 h u * ((atLabel j (adj h).toList).c0:ℝ)) := by
  intro r
  let l := fun h : ℕ => (pairing (atLabel j L.toList) (weightsAt n d k h):ℝ)
  let v := fun h : ℕ => (pairing (atLabel j R.toList) (weightsAt n d k h):ℝ)
  have hl := quartic_pair_reconstructs (atLabel j L.toList) n d k hd u
  have hr := quartic_pair_reconstructs (atLabel j R.toList) n d k hd u
  have elev := Polya.bernstein_interpolate l v u
  let b := fun h : Fin 6 => (((5-h.val:ℕ):ℝ)/5*l (min h.val 4) + (h.val:ℝ)/5*v (h.val-1))
  let a := fun h : Fin 6 => ((atLabel j (adj h).toList).c0:ℝ)
  have he (h : Fin 6) : (entryAt L R (adj h) n d k h j:ℝ) = 5*b h+120*(d:ℝ)^4*a h := by
    simp only [entryAt,l,v,b,a,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
      Int.cast_ofNat]; ring
  change (1-u)*(∑ h : Fin 5, Polya.bern 4 h u*l h) +
    u*(∑ h : Fin 5, Polya.bern 4 h u*v h) = ∑ h : Fin 6, Polya.bern 5 h u*b h at elev
  change ∑ h : Fin 5, Polya.bern 4 h u*l h = 24*(d:ℝ)^4*_ at hl
  change ∑ h : Fin 5, Polya.bern 4 h u*v h = 24*(d:ℝ)^4*_ at hr
  simp_rw [he, mul_add]
  rw [Finset.sum_add_distrib]
  calc
    _ = 5*(∑ h : Fin 6, Polya.bern 5 h u*b h) +
        120*(d:ℝ)^4*(∑ h : Fin 6, Polya.bern 5 h u*a h) := by
      simp only [Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
    _ = _ := by rw [← elev,hl,hr]; dsimp [r,a]; ring

end Polya.Dual

