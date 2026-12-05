import MinimumOverlap.Forms
import MinimumOverlap.Dual.Moves
import MinimumOverlap.Cells

namespace MinimumOverlap.Certificate.Forms
open MinimumOverlap.Certificate.Dual

noncomputable def aug (u : ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => u-1/2
  | i+2 => z i

def coord (i : ℕ) (w : ℤ := 1) : Terms := [(i,w)]
def unitTerm := coord 0

def twiceCap (n i : ℕ) : Terms :=
  if i=0 then [(0,1),(1,-2)] else if i=n then [(0,1),(1,2)] else [(0,2)]

def cellForm (n i : ℕ) (neg : Bool) : Terms :=
  twiceCap n i ++ coord (i+2) (if neg then -2 else 2)

def side (b : Bool) : ℤ := if b then -1 else 1

theorem cap_value (n i : ℕ) (u : ℝ) (z : ℕ → ℝ) :
    Terms.eval (twiceCap n i) (aug u z) = 2*capacity n i u := by
  unfold twiceCap capacity; split_ifs <;> norm_num [Terms.eval,aug] <;> ring

theorem cell_value (n i : ℕ) (b : Bool) (u : ℝ) (z : ℕ → ℝ) :
    Terms.eval (cellForm n i b) (aug u z) = 2*(capacity n i u + side b*z i) := by
  rw [cellForm,Terms.eval_append,cap_value]; cases b <;> simp [coord,Terms.eval,side,aug] <;> ring

inductive SpinRef where
  | single (i : ℕ) (neg : Bool)
  | wrapped (negFirst negLast : Bool)

def SpinRef.linear (n : ℕ) : SpinRef → Terms
  | .single i neg => coord (i+2) (side neg)
  | .wrapped a b => coord 2 (side a) ++ coord (n+2) (side b)

private theorem ref_bound (n : ℕ) (r : SpinRef) (z : ℕ → ℝ) (u : ℝ)
    (hz : ∀ i, |z i| ≤ 1) (hw : |z 0| + |z n| ≤ 1) : |(r.linear n).eval (aug u z)| ≤ 1 := by
  cases r with
  | single i neg => cases neg <;> simpa [SpinRef.linear,coord,side,Terms.eval,aug] using hz i
  | wrapped a b =>
    rw [SpinRef.linear,Terms.eval_append]
    cases a <;> cases b <;> simp [coord,Terms.eval,aug,side] <;> apply (abs_add_le ..).trans <;> simpa using hw

def pairs : List Terms → Form
  | [] => []
  | t::ts => ts.map (fun q => ⟨1,t,q⟩) ++ pairs ts

private theorem pairs_value (ts : List Terms) (v : ℕ → ℝ) :
    value (pairs ts) v = pairSum (ts.map (fun t => t.eval v)) := by
  induction ts with
  | nil => simp [pairs,pairSum,value]
  | cons t ts ih =>
    simp only [pairs,value_append,ih,List.map_cons,pairSum]
    congr 1; simp [value,List.map_map,Function.comp_def,← List.sum_map_mul_left]

def scaleForm (w : ℤ) (p : Form) := p.map (fun t => {t with weight := w*t.weight})

theorem scale_value (w : ℤ) (p : Form) (v : ℕ → ℝ) : value (scaleForm w p) v = w*value p v := by
  induction p with
  | nil => simp [scaleForm,value]
  | cons t ts ih =>
    simp only [scaleForm,List.map_cons,value,List.sum_cons,Int.cast_mul] at ih ⊢
    rw [ih,mul_add]; ring

inductive Cut where
  | clique (weight : ℕ) (first : SpinRef) (rest : List (SpinRef × SpinRef))
  | mass (weight i j : ℕ) (leftNeg rightNeg : Bool)

def Cut.form (n : ℕ) : Cut → Form
  | .clique w first rest =>
    let xs := (first :: rest.flatMap (fun p => [p.1,p.2])).map (SpinRef.linear n)
    scaleForm w (⟨rest.length,unitTerm,unitTerm⟩ :: pairs xs)
  | .mass w i j a b => [⟨w,cellForm n i a,cellForm n j b⟩]

/-- The box products and odd (including wrapped) clique polynomials are valid
for arbitrary fractional spins at each phase. -/
theorem cut_nonnegative (n : ℕ) (hn : 0 < n) (cut : Cut) (z : ℕ → ℝ) (u : ℝ)
    (hu : u ∈ Set.Icc 0 1) (hz : ∀ i, |z i| ≤ capacity n i u) : 0 ≤ value (cut.form n) (aug u z) := by
  have unit (i : ℕ) : |z i| ≤ 1 := (hz i).trans (by unfold capacity; split_ifs <;> linarith [hu.1,hu.2])
  have wrap : |z 0| + |z n| ≤ 1 := by
    have H := add_le_add (hz 0) (hz n); simpa [capacity,hn.ne'] using H
  cases cut with
  | mass w i j a b =>
    simp only [Cut.form,value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,cell_value]
    have pos (i : ℕ) (b : Bool) : 0 ≤ capacity n i u + side b*z i := by
      cases b <;> simp [side] <;> linarith [(abs_le.mp (hz i)).1,(abs_le.mp (hz i)).2]
    exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (pos i a))) (mul_nonneg (by norm_num) (pos j b))
  | clique w first rest =>
    let xs := first :: rest.flatMap (fun p => [p.1,p.2])
    let ys := (xs.map (SpinRef.linear n)).map (fun t => t.eval (aug u z))
    have len : ys.length = 1+2*rest.length := by
      simp only [ys,xs,List.length_map,List.length_cons]
      have H : (rest.flatMap (fun p => [p.1,p.2])).length = 2*rest.length := by
        induction rest with | nil => simp | cons x xs ih => simp [ih]; omega
      rw [H]; omega
    have odd : Odd ys.length := ⟨rest.length,by omega⟩
    have h := odd_clique ys (by intro y hy; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy; obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr; exact ref_bound n s z u unit wrap) odd
    rw [len] at h; push_cast at h
    unfold Cut.form; rw [scale_value]; apply mul_nonneg (Nat.cast_nonneg _)
    have consVal (t : Product) (p : Form) (v : ℕ → ℝ) : value (t::p) v = (t.weight:ℝ)*t.left.eval v*t.right.eval v + value p v := rfl
    rw [consVal,pairs_value]; change 0 ≤ ((rest.length:ℤ):ℝ)*unitTerm.eval (aug u z)*unitTerm.eval (aug u z) + pairSum ys
    simp [unitTerm,coord,Terms.eval,aug]; linarith

end MinimumOverlap.Certificate.Forms
