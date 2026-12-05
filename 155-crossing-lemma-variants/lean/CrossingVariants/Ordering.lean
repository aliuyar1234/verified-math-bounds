import CrossingVariants.Marginals

namespace CrossingVariants

def Fweight (a p : Q) (j : Nat) := binomial (p^2) j (priority a) 0
def Hweight (l : Line) (p : Q) (j : Nat) := binomial p j (bonus l.a l.b) 0

/-- Average (2) over the actual vertex sample; both sums use the same sample. -/
theorem ordering_budget {S l p} (F : DrawingSemantics S) (line : Valid S l)
    (ha : 0 ≤ l.a) (hp : 0 < p) (hu : p ≤ 1) {n m X} (d : S n m X) :
    let P := F.presentation d
    let C := DrawingSemantics.orderingChart P
    p*total P.edges (fun e => Fweight l.a p (C.partners e).length)+
    total (List.finRange P.dimension) (fun i => Hweight l p (degreeAt P P.edges i)) ≤ l.b*n := by
  let P := F.presentation d
  let C := DrawingSemantics.orderingChart P
  let V := List.finRange P.dimension
  let es := activeEdges P.endpoints
  let val := fun s e => priority l.a ((es s P.edges).countP (P.crosses e))
  let vval := fun s i => oneIf (coordinate _ s i)*bonus l.a l.b (degreeAt P (es s P.edges) i)
  have ex := expect_mono (Rat.le_of_lt hp) hu _ (fun s => pruning_priority F line ha d s)
  have eq (s) : total (es s P.edges) (val s) = total P.edges
      (fun e => oneIf (survives _ (P.endpoints e) s)*val s e) := total_filter .. 
  change (expect p _ fun s => total (es s P.edges) (val s) + total V (vval s)) ≤
    expect p _ (fun s => l.b*observed P.vertices s) at ex
  have add (f g : Mask P.dimension → Q) := expect_linear p 1 1 P.dimension f g
  simp only [Rat.one_mul] at add
  have rhs := expect_linear p l.b 0 P.dimension (observed P.vertices) (fun _ => 0)
  simp only [Rat.zero_mul,Rat.add_zero] at rhs
  rw [expected_uniform _ _ 1 (show ∀ w ∈ P.vertices, size _ w = 1 from P.cylinders.vertexSize),Rat.pow_one] at rhs
  simp only [eq,add,expect_total,rhs] at ex
  have edge := total_mono P.edges (fun e he => partner_marginal C (a := l.a) hp hu e he)
  have vert := total_mono V (fun i _ => vertex_bonus_marginal P i (a := l.a) (b := l.b) (Rat.le_of_lt hp) hu)
  have scale {α : Type} (ls : List α) (c : Q) (f : α → Q) : total ls (fun x => c*f x) = c*total ls f := by
    simpa only [Rat.zero_mul,Rat.add_zero] using total_linear ls c 0 f (fun _ => 0)
  rw [scale] at edge vert
  change p^2*total P.edges (fun e => Fweight l.a p (C.partners e).length) ≤
    total P.edges (fun e => expect p _ (fun s => oneIf (survives _ (P.endpoints e) s)*val s e)) at edge
  change p*total V (fun i => Hweight l p (degreeAt P P.edges i)) ≤ total V
    (fun i => expect p _ (fun s => vval s i)) at vert
  have nv : (P.vertices.length : Q) = n := by rw [P.vertex_length]; exact F.vertexCount d
  dsimp only
  apply Rat.le_of_mul_le_mul_right (c := p) _ hp
  rw [nv] at ex
  grind only

theorem sum_support {f : Nat → Q} (cv : Convex f) (k : Nat) (ls : List α) (j : α → Nat) :
    (f k+(k : Q)*(f k-f (k+1)))*ls.length-(f k-f (k+1))*total ls (fun e => (j e : Q)) ≤
    total ls (fun e => f (j e)) := by
  let s := f k-f (k+1)
  have low := total_mono ls (f := fun e => (f k+k*s)*1+(-s)*(j e : Q)) (g := fun e => f (j e)) (by
    intro e _; have H := extended_secant cv k (j e); unfold delta at H; dsimp [s]; grind)
  rw [total_linear,total_const] at low; dsimp only [s] at low; grind

/-- Sufficient comparisons for any rational weakening of the exact affine line. -/
theorem ordering_rule {S l p} (F : DrawingSemantics S) (line : Valid S l)
    (ha : 0 ≤ l.a) (hp : 0 < p) (hu : p ≤ 1) (k j : Nat) (out : Line)
    (spos : 0 < Fweight l.a p k-Fweight l.a p (k+1))
    (bounds : let f := Fweight l.a p; let h := Hweight l p
      let s := f k-f (k+1); let u := h j-h (j+1)
      2*p*s*out.a ≤ p*(f k+k*s)-2*u ∧ l.b-h j-j*u ≤ 2*p*s*out.b) :
    Valid S out := by
  intro n m X d
  let P := F.presentation d
  let C := DrawingSemantics.orderingChart P
  let V := List.finRange P.dimension
  let f := Fweight l.a p
  let h := Hweight l p
  let s := f k-f (k+1)
  let u := h j-h (j+1)
  obtain ⟨hl,hh⟩ := pow_unit (Rat.le_of_lt hp) hu 2
  have ef := sum_support (sampled_convex hl hh (priority_convex l.a) 0) k P.edges (fun e => (C.partners e).length)
  have vh := sum_support (sampled_convex (Rat.le_of_lt hp) hu (bonus_convex l.a l.b) 0) j V (degreeAt P P.edges)
  have ec : total P.edges (fun e => ((C.partners e).length : Q)) = 2*X := by
    change total P.edges (fun e => ((P.edges.filter (P.crosses e)).length : Q)) = _
    rw [degree_handshake _ P.loopless P.symmetric,F.crossingCount d]
  have vc : total V (fun i => (degreeAt P P.edges i : Q)) = 2*m := by
    have H := degree_sum (P.edges.map P.endpoints)
    rw [total_congr (P.edges.map P.endpoints) (g := fun _ => 2) (by intro w hw; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw; rw [P.two e he]; rfl),total_const,List.length_map] at H
    change total V _ = _ at H; rw [show (P.edges.length : Q) = m from F.edgeCount d] at H; exact H.trans (Rat.mul_comm ..)
  have en : (P.edges.length : Q) = m := F.edgeCount d
  have vn : (V.length : Q) = n := by simp only [V,List.length_finRange]; exact F.vertexCount d
  change (f k+k*s)*_ - s*total P.edges _ ≤ total P.edges _ at ef
  change (h j+j*u)*_ - u*total V _ ≤ total V _ at vh
  rw [ec,en] at ef; rw [vc,vn] at vh
  have e := Rat.mul_le_mul_of_nonneg_left ef (Rat.le_of_lt hp)
  have budget := ordering_budget F line ha hp hu d
  change p*total P.edges (fun e => f (C.partners e).length)+total V (fun i => h (degreeAt P P.edges i)) ≤ l.b*n at budget
  have hm : 0 ≤ m := by rw [← en]; exact_mod_cast Nat.zero_le _
  have hn : 0 ≤ n := by rw [← vn]; exact_mod_cast Nat.zero_le _
  have A := Rat.mul_le_mul_of_nonneg_right bounds.1 hm
  have B := Rat.mul_le_mul_of_nonneg_right bounds.2 hn
  change 2*p*s*out.a*m ≤ (p*(f k+k*s)-2*u)*m at A
  change (l.b-h j-j*u)*n ≤ 2*p*s*out.b*n at B
  have pos : 0 < 2*p*s := Rat.mul_pos (Rat.mul_pos (by decide +kernel) hp) spos
  apply Rat.le_of_mul_le_mul_right (c := 2*p*s) _ pos
  have combined : p*((f k+k*s)*m-s*(2*X))+((h j+j*u)*n-u*(2*m)) ≤ l.b*n := Rat.le_trans (Lean.Grind.OrderedAdd.add_le_add e vh) budget
  clear e vh ef budget
  grind only

def exactOrdering (l : Line) (p : Q) (k j : Nat) : Line :=
  let f := Fweight l.a p; let h := Hweight l p
  let s := f k-f (k+1); let u := h j-h (j+1)
  ⟨(k : Q)/2+f k/(2*s)-u/(p*s),(l.b-h j-j*u)/(2*p*s)⟩

theorem amplified_global_line {S l p} (F : DrawingSemantics S) (line : Valid S l)
    (ha : 0 ≤ l.a) (hp : 0 < p) (hu : p ≤ 1) (k j : Nat)
    (hs : 0 < Fweight l.a p k-Fweight l.a p (k+1)) : Valid S (exactOrdering l p k j) := by
  apply ordering_rule F line ha hp hu k j _ hs
  let f := Fweight l.a p; let h := Hweight l p; let s := f k-f (k+1); let u := h j-h (j+1)
  have pos := Rat.mul_pos hp hs
  have nz : 2*p*s ≠ 0 := by change 0 < p*s at pos; grind
  have := Rat.div_mul_cancel (a := f k) (show 2*s ≠ 0 by change 0 < s at hs; grind)
  have := Rat.div_mul_cancel (a := u) (show p*s ≠ 0 by grind)
  have := Rat.div_mul_cancel (a := l.b-h j-j*u) nz
  change 2*p*s*((k : Q)/2+f k/(2*s)-u/(p*s)) ≤ p*(f k+k*s)-2*u ∧ _
  change _ ∧ l.b-h j-j*u ≤ 2*p*s*((l.b-h j-j*u)/(2*p*s))
  constructor
  · suffices eq : 2*p*s*((k : Q)/2+f k/(2*s)-u/(p*s)) = p*(f k+k*s)-2*u by rw [eq]; exact Rat.le_refl
    calc
      _ = p*((f k/(2*s))*(2*s)) + p*k*s - 2*((u/(p*s))*(p*s)) := by grind
      _ = _ := by grind
  · grind
end CrossingVariants
