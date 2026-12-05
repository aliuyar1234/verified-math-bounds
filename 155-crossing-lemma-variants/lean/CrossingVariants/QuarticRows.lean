import CrossingVariants.Quartic
import CrossingVariants.Pruning
namespace CrossingVariants

def degreeProfile (P : DrawingPresentation) := (List.finRange P.dimension).map (degreeAt P P.edges)
def splitSize (d : Q) := (3*d).ceil.toNat

theorem splitSize_bounds {d : Q} (hd : 0 ≤ d) :
    3*d ≤ (splitSize d : Q) ∧ (splitSize d : Q) < 3*d+1 := by
  have H := Rat.le_ceil (x := 3*d)
  have U := Rat.ceil_lt (x := 3*d)
  have nonneg : (0 : Int) ≤ (3*d).ceil := Rat.intCast_le_intCast.mp (show (0 : Int) ≤ ((3*d).ceil : Q) by grind)
  have eq : ((splitSize d : Nat) : Q) = ((3*d).ceil : Q) := by
    change (((3*d).ceil.toNat : Nat) : Q) = _
    rw [← Rat.intCast_natCast,Int.toNat_of_nonneg nonneg]
  rw [eq]; exact ⟨H,U⟩

/-- Only graphs in the geometric (four-cycle-free) class supply this construction. -/
def PathGeometry {S} (F : DrawingSemantics S) :=
  ∀ {n m X} (mem : S n m X), 0 < n → 4*n ≤ m →
    PathDrawing (degreeProfile (F.presentation mem)) (splitSize (m/n)) m X

theorem quartic_normalized {S} (F : DrawingSemantics S) (G : PathGeometry F)
    {n m X} (mem : S n m X) (hn : 0 < n) (hm : 4*n ≤ m) :
    quarticRate (m/n)*(m/n)^4*n ≤ X := by
  let P := F.presentation mem
  let ds := degreeProfile P
  have len : (ds.length : Q) = n := by simp only [ds,degreeProfile,List.length_map,List.length_finRange]; exact F.vertexCount mem
  have hand := degree_sum (P.edges.map P.endpoints)
  rw [total_congr (P.edges.map P.endpoints) (g := fun _ => 2) (by
      intro w hw; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw; rw [P.two e he]; rfl),total_const,List.length_map,
      show (P.edges.length : Q) = m from F.edgeCount mem] at hand
  have degree : total ds (fun h => (h : Q)) = 2*m := by
    simpa only [ds,degreeProfile,total,List.map_map,Function.comp_def,degreeAt,Rat.mul_comm m] using hand
  have den := Rat.div_mul_cancel (a := m) (Rat.ne_of_gt hn)
  have hd : 4 ≤ m/n := Rat.le_of_mul_le_mul_right (by rw [den]; exact hm) hn
  obtain ⟨dl,du⟩ := splitSize_bounds (d := m/n) (by grind)
  have hx : 0 ≤ X := by rw [← F.crossingCount mem]; unfold numberX; exact_mod_cast Nat.zero_le _
  exact quartic_from_paths ds _ len degree den.symm hn hd hx dl (Rat.le_of_lt du) (G mem hn hm)

theorem quartic_equation_eight {S} (F : DrawingSemantics S) (G : PathGeometry F)
    {n m X} (mem : S n m X) (hn : 0 < n) (hm : 4*n ≤ m) :
    quarticRate (m/n)*m^4/n^3 ≤ X := by
  have H := quartic_normalized F G mem hn hm
  have x := Rat.div_mul_cancel (a := m) (Rat.ne_of_gt hn)
  have n3 := Rat.pow_pos (n := 3) hn
  apply Rat.le_of_mul_le_mul_right (c := n^3) _ n3
  rw [Rat.div_mul_cancel (Rat.ne_of_gt n3)]
  have scale := Rat.mul_le_mul_of_nonneg_right H (Rat.le_of_lt n3)
  calc
    _ = quarticRate (m/n)*((m/n)*n)^4 := by rw [x]
    _ = quarticRate (m/n)*(m/n)^4*n*n^3 := by grind
    _ ≤ _ := scale

private theorem inv_pos' {a : Q} (ha : 0 < a) : 0 < 1/a := by
  simpa only [Rat.div_def,Rat.one_mul] using Rat.inv_pos.mpr ha

theorem quartic_mono {a b : Q} (ha : 4 ≤ a) (ab : a ≤ b) : quarticRate a ≤ quarticRate b := by
  have pa : 0 < a := by grind
  have pb : 0 < b := by grind
  let u := 1/a; let v := 1/b
  have eu : u*a=1 := Rat.div_mul_cancel (Rat.ne_of_gt pa)
  have ev : v*b=1 := Rat.div_mul_cancel (Rat.ne_of_gt pb)
  have pu : 0 < u := inv_pos' pa; have pv : 0 < v := inv_pos' pb
  have vu : v ≤ u := Rat.le_of_mul_le_mul_right (c := a*b) (by
    calc
      v*(a*b) = a*(v*b) := by grind
      _ = a := by rw [ev]; grind
      _ ≤ b := ab
      _ = (u*a)*b := by rw [eu]; grind
      _ = u*(a*b) := by grind) (Rat.mul_pos pa pb)
  have umax : u ≤ 1 := Rat.le_of_mul_le_mul_right (c := a) (by rw [eu]; grind) pa
  have mul {x y z w : Q} (h₁ : x ≤ z) (h₂ : y ≤ w) (hy : 0≤y) (hz : 0≤z) : x*y ≤ z*w :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h₁ hy) (Rat.mul_le_mul_of_nonneg_left h₂ hz)
  have u2 := mul vu vu (Rat.le_of_lt pv) (Rat.le_of_lt pu)
  have minus := mul u2 (show 3+v ≤ 3+u by grind) (show 0≤3+v by grind) (Rat.mul_nonneg (Rat.le_of_lt pu) (Rat.le_of_lt pu))
  have A : (13/8 : Q)-u ≤ 13/8-v := by grind
  have Apos : 0 ≤ (13/8 : Q)-u := by grind
  have Bpos : 0 ≤ (13/8 : Q)-v := by grind
  have plus := mul (mul A A Apos Bpos) A Apos (Rat.mul_nonneg Bpos Bpos)
  have rewriteRate (x w : Q) (hx : 0<x) (eq : w*x=1) :
      quarticRate x = 18/17689*(13/8-w)^3-5/16*(w*w)*(3+w) := by
    have eqw : 1/x = w := by apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right (c := x) _ hx <;>
      rw [Rat.div_mul_cancel (Rat.ne_of_gt hx),eq] <;> exact Rat.le_refl
    have h2 := Rat.pow_pos (n := 2) hx
    have hden : 0 < 16*x^2 := by grind
    have coeff : 5/(16*x^2) = 5/16*(w*w) := by
      have ep : w*w*x^2 = (w*x)^2 := by grind
      rw [eq] at ep
      have div := Rat.div_mul_cancel (a := 5) (Rat.ne_of_gt hden)
      apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right (c := 16*x^2) _ hden <;> grind
    unfold quarticRate; rw [eqw,coeff]
  rw [rewriteRate a u pa eu,rewriteRate b v pb ev]
  grind

abbrev QuarticPair (S : DrawingClass) (d K C : Q) := ∀ {n m X},
  S n m X → 0 < n → d*n ≤ m → K*m^4/n^3 ≤ X ∧ C*m^3/n^2 ≤ X

theorem quartic_pair {S d K C} (F : DrawingSemantics S) (G : PathGeometry F)
    (test : decide (4 ≤ d ∧ 0 ≤ K ∧ K ≤ quarticRate d ∧ C ≤ d*K) = true) : QuarticPair S d K C := by
  intro n m X mem hn hm
  obtain ⟨hd,hK,hL,hC⟩ := of_decide_eq_true test
  let r := m/n
  have den : r*n=m := Rat.div_mul_cancel (Rat.ne_of_gt hn)
  have dr : d ≤ r := Rat.le_of_mul_le_mul_right (c := n) (by rw [den]; exact hm) hn
  have rate := Rat.le_trans hL (quartic_mono hd dr)
  have rn : 0≤r := by grind
  have n₃ := Rat.pow_pos (n := 3) hn; have n₂ := Rat.pow_pos (n := 2) hn
  have H := quartic_normalized F G mem hn (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hd (Rat.le_of_lt hn)) hm)
  change quarticRate r*r^4*n ≤ X at H
  have K₄ := Rat.mul_le_mul_of_nonneg_right rate (Rat.mul_nonneg (Rat.pow_nonneg (n := 4) rn) (Rat.le_of_lt hn))
  have L : K*r^4*n ≤ X := by grind
  have c := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hC (Rat.mul_le_mul_of_nonneg_right dr hK))
    (Rat.mul_nonneg (Rat.pow_nonneg (n := 3) rn) (Rat.le_of_lt hn))
  have C₃ : C*r^3*n ≤ X := by grind
  constructor
  · apply Rat.le_of_mul_le_mul_right (c := n^3) _ n₃
    rw [Rat.div_mul_cancel (Rat.ne_of_gt n₃),← den]
    have := Rat.mul_le_mul_of_nonneg_right L (Rat.le_of_lt n₃); grind
  · apply Rat.le_of_mul_le_mul_right (c := n^2) _ n₂
    rw [Rat.div_mul_cancel (Rat.ne_of_gt n₂),← den]
    have := Rat.mul_le_mul_of_nonneg_right C₃ (Rat.le_of_lt n₂); grind

theorem quartic_25 {S} (F : DrawingSemantics S) (G : PathGeometry F) :
    QuarticPair S 25 (1/395) (5/79) := quartic_pair (d := 25) (K := (1/395)) (C := (5/79)) F G (by decide +kernel)

theorem quartic_30 {S} (F : DrawingSemantics S) (G : PathGeometry F) :
    QuarticPair S 30 (1/328) (15/164) := quartic_pair (d := 30) (K := (1/328)) (C := (15/164)) F G (by decide +kernel)

theorem quartic_40 {S} (F : DrawingSemantics S) (G : PathGeometry F) :
    QuarticPair S 40 (1/280) (1/7) := quartic_pair (d := 40) (K := (1/280)) (C := (1/7)) F G (by decide +kernel)

theorem quartic_50 {S} (F : DrawingSemantics S) (G : PathGeometry F) :
    QuarticPair S 50 (1/262) (25/131) := quartic_pair (d := 50) (K := (1/262)) (C := (25/131)) F G (by decide +kernel)

theorem quartic_100 {S} (F : DrawingSemantics S) (G : PathGeometry F) :
    QuarticPair S 100 (3286747/784000000) (3286747/7840000) := quartic_pair (d := 100) (K := (3286747/784000000)) (C := (3286747/7840000)) F G (by decide +kernel)
end CrossingVariants
