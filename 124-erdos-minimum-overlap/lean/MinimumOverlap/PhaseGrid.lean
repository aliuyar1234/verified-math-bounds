import MinimumOverlap.PhaseRows
import MinimumOverlap.GridWindow

namespace MinimumOverlap.Certificate.Forms.CutPacking
open MinimumOverlap.Certificate.Dual

private theorem total_code (xs : List Stats) : (total xs).code=(xs.map Stats.code).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => change a.code+(total xs).code=_; simp [ih]

private theorem range_fin (n : ℕ) (g : ℕ → ℤ) : ((List.range n).map g).sum=∑ k : Fin n, g k := by
  rw [← List.sum_toFinset _ List.nodup_range,Fin.sum_univ_eq_sum_range g,
    show (List.range n).toFinset = Finset.range n by ext; simp]

private theorem c0 (n i : ℕ) (hn : 0<n) (b : Bool) : (cellForm n i b).coeff 0 =
    2-(if i=0 then 1 else 0)-(if i=n then 1 else 0) := by
  by_cases z : i=0
  · subst i; simp [cellForm,twiceCap,coord,Terms.coeff,hn.ne]
  · by_cases q : i=n
    · subst i; simp [cellForm,twiceCap,coord,Terms.coeff,z]
    · simp [cellForm,twiceCap,coord,Terms.coeff,z,q]

private theorem transposed (m : Model) (b : Bool) (i k : ℕ) : lagAt m b i k = lagAt m (!b) k i := by cases b <;> rfl

def zeroCode (m : Model) (b : Bool) (W : Bool → ℕ → Window) : ℤ :=
  ((List.range (m.n+1)).map fun k =>
    (2*(W (!b) k).plain-lagAt m b 0 k-lagAt m b m.n k)*
      (inspect (m.n+3) (cellForm m.n k (!b))).code).sum

private theorem zero_code (m : Model) (hn : 0<m.n) (b : Bool) (W : Bool → ℕ → Window) (C : Bool → ℕ → Stats)
    (hw : ∀ s i, i≤m.n → W s i=window m.n (lagAt m s i))
    (hc : ∀ s i, i≤m.n → C s i=gridInner m (m.n+3) i s) : (gridOuter m 0 b C).code=zeroCode m b W := by
  let val (k : ℕ) := (inspect (m.n+3) (cellForm m.n k (!b))).code
  have E (i : Fin (m.n+1)) : (C b i).code=∑ k : Fin (m.n+1), lagAt m b i k * val k := by
    rw [hc _ _ (Nat.le_of_lt_succ i.isLt),gridInner,total_code,List.map_map,range_fin]; rfl
  have K (k : Fin (m.n+1)) : (W (!b) k).plain=∑ i : Fin (m.n+1), lagAt m b i k := by
    rw [hw _ _ (Nat.le_of_lt_succ k.isLt),window,range_fin]
    change (∑ i : Fin (m.n+1), lagAt m (!b) k i) = _
    apply Finset.sum_congr rfl; intro i _; exact (transposed m b i k).symm
  have side (g : ℕ → ℤ) (j : ℕ) (hj : j≤m.n) :
      (∑ i : Fin (m.n+1), if i.val=j then g i else 0)=g j := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i=j then g i else 0)]
    simp [Finset.mem_range,Nat.lt_succ_of_le hj]
  have pay (k : Fin (m.n+1)) : (∑ i : Fin (m.n+1), (cellForm m.n i b).coeff 0 * lagAt m b i k) =
      2*(W (!b) k).plain-lagAt m b 0 k-lagAt m b m.n k := by
    rw [K]; simp only [c0 m.n _ hn,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
      ← Finset.mul_sum,side (fun i => lagAt m b i k) 0 (Nat.zero_le _),side (fun i => lagAt m b i k) m.n le_rfl]
  rw [gridOuter,total_code,List.map_map,zeroCode,range_fin]
  change visitDot m.n 0 b (fun i => (C b i).code)=_
  rw [visit_sum]; simp_rw [E,Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  simp only [← mul_assoc,← Finset.sum_mul,pay,val]

def zeroGrid (m : Model) (b : Bool) (W : Bool → ℕ → Window) (C : Bool → ℕ → Stats) : Stats :=
  {gridOuter m 0 b C with code := zeroCode m b W}

def zeroRow (m : Model) (t : Tree) (W : Bool → ℕ → Window) (C : Bool → ℕ → Stats) : Stats :=
  ((((zeroGrid m false W C).add (zeroGrid m true W C)).add
    (projectQuick (m.n+3) 0 (symForm (body m)))).add ((t.phaseStats m.n 0).smul (-1)))

theorem zero_row (m : Model) (t : Tree) (W : Bool → ℕ → Window) (C : Bool → ℕ → Stats) (hn : 0<m.n)
    (hw : ∀ s i, i≤m.n → W s i=window m.n (lagAt m s i))
    (hc : ∀ s i, i≤m.n → C s i=gridInner m (m.n+3) i s) : rowStats m t C 0 = zeroRow m t W C := by
  have G (b : Bool) : gridOuter m 0 b C=zeroGrid m b W C := by
    unfold zeroGrid; rw [← zero_code m hn b W C hw hc]
  simp only [rowStats,zeroRow,G,phase_stats t m.n 0 (by decide)]

end MinimumOverlap.Certificate.Forms.CutPacking
