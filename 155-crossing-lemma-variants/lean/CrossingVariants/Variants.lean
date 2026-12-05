import CrossingVariants.Density
namespace CrossingVariants

inductive WeakVariant where
  | ocrMinus | ocr | pcrMinus | pcr | crMinus
  deriving DecidableEq, Repr

inductive StarredVariant where
  | ocrStar | ocrPlus
  deriving DecidableEq, Repr

/-- At fixed graph size an attaining drawing has a counted relation bounded
above by the requested crossing quantity. The class may be enlarged by keeping
non-minimizing inherited drawings when taking vertex/edge restrictions. -/
def Dominated (M S : DrawingClass) := ∀ {n m x}, M n m x → ∃ y, S n m y ∧ y ≤ x

theorem transfer_cubic {M S d D} (h : Dominated M S) (row : CubicClaim S d D) : CubicClaim M d D := by
  intro n m x mem hn hm
  obtain ⟨y,rel,le⟩ := h mem
  exact Rat.le_trans (row rel hn hm) le

theorem five_weak_affine {S B} {M : WeakVariant → DrawingClass}
    (F : DrawingSemantics S) (cut : BipartiteCuts F B) (seed : Valid B cutSeed)
    (dom : ∀ v, Dominated (M v) S) (v) : Valid (M v) ⟨2,8⟩ := by
  intro n m x mem; obtain ⟨y,rel,le⟩ := dom v mem
  exact Rat.le_trans (weak_cut_line F cut seed rel) le

theorem five_weak_at_six {S B} {M : WeakVariant → DrawingClass}
    (F : DrawingSemantics S) (cut : BipartiteCuts F B) (seed : Valid B cutSeed)
    (dom : ∀ v, Dominated (M v) S) (v) : CubicClaim (M v) 6 54 :=
  transfer_cubic (S := S) (M := M v) (dom v) (row_odd_6 F cut seed)

theorem five_weak_rows {S B} {M : WeakVariant → DrawingClass}
    (F : DrawingSemantics S) (FB : DrawingSemantics B) (cut : BipartiteCuts F B)
    (seed : Valid S oddSeed) (bi : Valid B cutSeed) (dom : ∀ v, Dominated (M v) S) (v) :
    CubicClaim (M v) 5 (6074999/100000) ∧ CubicClaim (M v) 6 54 ∧
    CubicClaim (M v) 10 (2277/50) ∧ CubicClaim (M v) 20 (1016/25) ∧
    CubicClaim (M v) 50 (3929/100) ∧ CubicClaim (M v) 100 (7813/200) ∧
    CubicClaim (M v) 10 (4803/100) ∧ CubicClaim (M v) 100 (22091/500) :=
  ⟨transfer_cubic (S := S) (M := M v) (dom v) (row_odd_5 F seed), five_weak_at_six F cut bi dom v,
   transfer_cubic (S := S) (M := M v) (dom v) (row_odd_10 F FB cut bi),transfer_cubic (S := S) (M := M v) (dom v) (row_odd_20 F FB cut bi),
   transfer_cubic (S := S) (M := M v) (dom v) (row_odd_50 F FB cut bi),transfer_cubic (S := S) (M := M v) (dom v) (row_odd_100 F FB cut bi),
   transfer_cubic (S := S) (M := M v) (dom v) (row_odd_uncut_10 F seed),transfer_cubic (S := S) (M := M v) (dom v) (row_odd_uncut_100 F seed)⟩

theorem both_starred_rows {S} {M : StarredVariant → DrawingClass} (F : DrawingSemantics S)
    (seed : Valid S oddSeed) (cap : F.DegreeCap 2 4) (dom : ∀ v, Dominated (M v) S) (v) :
    CubicClaim (M v) 7 (4011/100) ∧ CubicClaim (M v) 10 (1913/50) ∧ CubicClaim (M v) 100 (9049/250) :=
  ⟨transfer_cubic (S := S) (M := M v) (dom v) (row_star_7 F seed cap),transfer_cubic (S := S) (M := M v) (dom v) (row_star_10 F seed cap),
   transfer_cubic (S := S) (M := M v) (dom v) (row_star_100 F seed cap)⟩

theorem small_planar_comparisons :
    (5.0774 : Q)^3 < 2673/20 ∧ (4.778 : Q)^3 < 891/8 ∧
    (3.92781 : Q)^3 < 190125/3136 ∧ (4.8624 : Q)^3 < 3764475/31360 ∧
    (4.577 : Q)^3 < 1254825/12544 ∧ (3.59614 : Q)^3 < 11163/240 ∧
    (4.48 : Q)^3 < 368379/4000 ∧ (4.2 : Q)^3 < 122793/1600 := by decide +kernel

/-- Equation (7) for any rational anchor, including the optimizing clipped choice. -/
theorem final_vertex_sampling {S l} (F : DrawingSemantics S) (line : Valid S l)
    {d z n m X : Q} (mem : S n m X) (hn : 0 < n) (hm : d*n ≤ m) (hz : 0 < z) (le : z ≤ d) :
    anchored l.a l.b z*m^3/n^2 ≤ X := by
  by_cases pos : 0 < anchored l.a l.b z
  · let K := anchored l.a l.b z
    have e : 1/(1/K) = K := by simp [Rat.div_def,Rat.inv_inv]
    have H := anchored_rule (D := 1/K) F.sampling line hz le (by rw [e]; exact Rat.le_refl) mem hn hm
    rw [e] at H; exact H
  · have hx : 0 ≤ X := by rw [← F.crossingCount mem]; unfold numberX; exact_mod_cast Nat.zero_le _
    have mn : 0 ≤ m := by rw [← F.edgeCount mem]; exact_mod_cast Nat.zero_le _
    have n2 := Rat.pow_pos (n := 2) hn
    have h := Rat.mul_le_mul_of_nonneg_right (show anchored l.a l.b z ≤ 0 by grind) (Rat.pow_nonneg (n := 3) mn)
    apply Rat.le_trans _ hx
    apply Rat.le_of_mul_le_mul_right (c := n^2) _ n2
    rw [Rat.div_mul_cancel (Rat.ne_of_gt n2)]; grind
end CrossingVariants

namespace CrossingVariants
theorem ordering_shapes (l : Line) {p : Q} (ha : 0 ≤ l.a) (hp : 0 ≤ p) (hu : p ≤ 1) :
    Convex (priority l.a) ∧ Decreasing (priority l.a) ∧
    Convex (Fweight l.a p) ∧ Decreasing (Fweight l.a p) ∧
    Convex (Hweight l p) ∧ Decreasing (Hweight l p) := by
  obtain ⟨lo,hi⟩ := pow_unit hp hu 2
  exact ⟨priority_convex _,priority_decreasing _,
    sampled_convex lo hi (priority_convex _) 0,sampled_decreasing lo hi (priority_decreasing _) 0,
    sampled_convex hp hu (bonus_convex l.a l.b) 0,sampled_decreasing hp hu (bonus_decreasing ha) 0⟩
end CrossingVariants

namespace CrossingVariants

def apart : (n : Nat) → Mask n → Mask n → Bool
  | 0, _, _ => true
  | n+1, (a,w), (b,v) => !(a && b) && apart n w v

theorem apart_iff (n) (w v : Mask n) : apart n w v = true ↔ disjoint n w v := by
  induction n with
  | zero => simp [apart,disjoint]
  | succ n ih =>
    obtain ⟨a,w⟩ := w; obtain ⟨b,v⟩ := v; cases a <;> cases b <;> simp [apart,disjoint,ih]

/-- Crossing multiplicities in an actual drawing. These data identify the
independently odd relation; the comparison between each count is proved. -/
structure OddMultiplicities (P : DrawingPresentation) where
  times : Nat → Nat → Nat
  symmetric : ∀ i j, times i j = times j i
  relation : ∀ i ∈ P.edges, ∀ j ∈ P.edges, P.crosses i j =
    (apart P.dimension (P.endpoints i) (P.endpoints j) && decide (times i j % 2 = 1))

def weakScore (v : WeakVariant) (independent : Bool) (k : Nat) : Q := match v with
  | .ocrMinus => oneIf (independent && decide (k%2=1))
  | .ocr => oneIf (decide (k%2=1))
  | .pcrMinus => oneIf (independent && decide (0<k))
  | .pcr => oneIf (decide (0<k))
  | .crMinus => if independent then (k : Q) else 0

def pairTotal (weight : Nat → Nat → Q) : List Nat → Q
  | [] => 0
  | i::xs => total xs (weight i)+pairTotal weight xs

def OddMultiplicities.measure {P} (D : OddMultiplicities P) (v : WeakVariant) :=
  pairTotal (fun i j => weakScore v (apart P.dimension (P.endpoints i) (P.endpoints j)) (D.times i j)) P.edges

theorem odd_score_lower (v : WeakVariant) (b : Bool) (k : Nat) :
    oneIf (b && decide (k%2=1)) ≤ weakScore v b k := by
  have n : (0 : Q) ≤ k := by exact_mod_cast Nat.zero_le _
  by_cases zero : k=0
  · subst k; cases b <;> cases v <;> decide +kernel
  · have kn : 0<k := by omega
    have pr : (1 : Q) ≤ k := by exact_mod_cast kn
    cases v <;> cases b <;> by_cases odd : k%2=1 <;> simp [weakScore,oneIf,kn,odd] <;> grind

theorem weak_measure_dominates (P : DrawingPresentation) (D : OddMultiplicities P) (v : WeakVariant) :
    numberX P.crosses P.edges ≤ D.measure v := by
  let score := fun i j => weakScore v (apart P.dimension (P.endpoints i) (P.endpoints j)) (D.times i j)
  have bound (ls : List Nat) (sub : ∀ i ∈ ls, i ∈ P.edges) : numberX P.crosses ls ≤ pairTotal score ls := by
    induction ls with
    | nil => exact Rat.le_refl
    | cons i ls ih =>
      have one := total_mono ls (f := fun j => oneIf (P.crosses i j)) (g := score i) (by
        intro j hj; rw [D.relation i (sub i (by simp)) j (sub j (by simp [hj]))]
        exact odd_score_lower ..)
      rw [indic_count] at one
      rw [numberX_cons,pairTotal]
      exact Lean.Grind.OrderedAdd.add_le_add one (ih (fun j hj => sub j (by simp [hj])))
  exact bound _ (fun _ h => h)

/-- Every value is the score of a drawing, so every attained minimum is included. -/
def WeakMeasurement (S : DrawingClass) (v : WeakVariant) : DrawingClass := fun n m X =>
  ∃ P : DrawingPresentation, ∃ D : OddMultiplicities P,
    (P.dimension : Q) = n ∧ (P.edges.length : Q) = m ∧ S n m (numberX P.crosses P.edges) ∧ D.measure v = X

theorem weak_measurement_comparison (S : DrawingClass) (v : WeakVariant) : Dominated (WeakMeasurement S v) S := by
  intro n m X mem; obtain ⟨P,D,_,_,rel,rfl⟩ := mem
  exact ⟨_,rel,weak_measure_dominates P D v⟩

theorem five_weak_measured_rows {S B} (F : DrawingSemantics S) (FB : DrawingSemantics B)
    (cut : BipartiteCuts F B) (seed : Valid S oddSeed) (bi : Valid B cutSeed) (v : WeakVariant) :
    let M := WeakMeasurement S v
    CubicClaim M 5 (6074999/100000) ∧ CubicClaim M 6 54 ∧ CubicClaim M 10 (2277/50) ∧
    CubicClaim M 20 (1016/25) ∧ CubicClaim M 50 (3929/100) ∧ CubicClaim M 100 (7813/200) ∧
    CubicClaim M 10 (4803/100) ∧ CubicClaim M 100 (22091/500) :=
  five_weak_rows (M := WeakMeasurement S) F FB cut seed bi (weak_measurement_comparison S) v
end CrossingVariants
