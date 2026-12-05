import MinimumOverlap.DigitIdentity
import MinimumOverlap.LeafEntries

namespace MinimumOverlap.Certificate.Forms
open MinimumOverlap.Certificate.Dual
namespace CutPacking

structure Stats where
  code : ℤ
  budget : ℕ
  fits : Bool
  deriving DecidableEq

def Stats.add (a b : Stats) : Stats := ⟨a.code+b.code,a.budget+b.budget,a.fits && b.fits⟩
def inspect (n : ℕ) (s : Terms) : Stats :=
  ⟨s.eval (fun i => (Packed.place i:ℤ)),s.budget,s.all (fun a => a.1<n)⟩

private theorem inspect_append (n : ℕ) (s t : Terms) : inspect n (s++t) = (inspect n s).add (inspect n t) := by
  simp [inspect,Stats.add,Terms.eval,Terms.budget]

def scaled (w : ℤ) (s : Terms) : Terms := s.map fun a => (a.1,w*a.2)

private theorem scaled_coeff (w : ℤ) (s : Terms) (a : ℕ) : (scaled w s).coeff a = w*s.coeff a := by
  induction s with
  | nil => simp [scaled,Terms.coeff]
  | cons p ps ih =>
    simp only [scaled,Terms.coeff,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,mul_add]; split <;> simp_all

private theorem inspect_scaled (n : ℕ) (w : ℤ) (s : Terms) :
    inspect n (scaled w s) = ⟨w*(inspect n s).code,w.natAbs*(inspect n s).budget,(inspect n s).fits⟩ := by
  simp [inspect,scaled,Terms.eval,Terms.budget,List.map_map,Function.comp_def,mul_assoc,List.sum_map_mul_left,Int.natAbs_mul]

def project (p : Form) (a : ℕ) : Terms :=
  p.flatMap (fun t => let w:=t.weight*t.left.coeff a; if w=0 then [] else scaled w t.right)

theorem project_coeff (p : Form) (a b : ℕ) : (project p a).coeff b = entry p a b := by
  induction p with
  | nil => simp [project,entry,Terms.coeff]
  | cons t ts ih =>
    change Terms.coeff ((_ : Terms) ++ project ts a) b = _ + entry ts a b
    rw [show ∀ x y : Terms, Terms.coeff (x++y) b = x.coeff b+y.coeff b by intros; simp [Terms.coeff],ih]
    dsimp only; split
    · rename_i h; rw [h,zero_mul]; rfl
    · rw [scaled_coeff]

def projectStats (n a : ℕ) : Form → Stats
  | [] => ⟨0,0,true⟩
  | t::ts =>
    let w := t.weight*t.left.coeff a
    if w=0 then projectStats n a ts else
    let s := inspect n t.right
    (⟨w*s.code,w.natAbs*s.budget,s.fits⟩ : Stats).add (projectStats n a ts)

theorem project_stats (n a : ℕ) (p : Form) : projectStats n a p = inspect n (project p a) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [project,projectStats,List.flatMap_cons,inspect_append,ih]
    split
    · simp [inspect,Stats.add,Terms.eval,Terms.budget]
    · rw [inspect_scaled]

def mirror (p : Form) := p.map (fun t => { t with left := t.right, right := t.left })
def symForm (p : Form) := p ++ mirror p

theorem sym_entry (p : Form) (a b : ℕ) : entry (symForm p) a b = entry p a b + entry p b a := by
  simp only [symForm,entry_append]; congr 1
  unfold mirror entry; rw [List.map_map]; congr 1
  apply List.map_congr_left; intro t _; dsimp; ring

inductive Tree where
  | leaf (mask : ℕ) (cut : Cut)
  | node (mask : ℕ) (l r : Tree)

def Tree.mask : Tree → ℕ
  | .leaf b _ => b
  | .node b _ _ => b

def Tree.cuts : Tree → List Cut
  | .leaf _ c => [c]
  | .node _ l r => l.cuts ++ r.cuts

def Tree.valid (n : ℕ) : Tree → Bool
  | .leaf b c => ((symForm (c.form n)).all fun t => t.left.all fun a => b.testBit a.1) && shape (c.form n) (n+3)
  | .node b l r => (l.mask ||| r.mask == b) && l.valid n && r.valid n

theorem node_valid {b n : ℕ} {l r : Tree} (h : l.mask ||| r.mask = b)
    (hl : l.valid n = true) (hr : r.valid n = true) : (Tree.node b l r).valid n = true := by simp [Tree.valid,h,hl,hr]

def Tree.terms (n a : ℕ) : Tree → Terms
  | .leaf b c => if b.testBit a then project (symForm (c.form n)) a else []
  | .node b l r => if b.testBit a then l.terms n a ++ r.terms n a else []

private theorem off (t : Tree) (n a : ℕ) (h : t.mask.testBit a=false) : t.terms n a = [] := by
  cases t <;> simp_all [Tree.terms,Tree.mask]

private theorem no_entry (p : Form) (mask a b : ℕ) (hp : p.all (fun t => t.left.all fun x => mask.testBit x.1) = true)
    (h : mask.testBit a = false) : entry p a b=0 := by
  unfold entry; apply List.sum_eq_zero
  intro k hk; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
  have ht' := List.all_eq_true.mp hp _ ht
  have z : t.left.coeff a = 0 := by
    unfold Terms.coeff; apply List.sum_eq_zero; intro k hk
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hk
    have H := List.all_eq_true.mp ht' _ hs
    have ne : s.1 ≠ a := fun e => by rw [e,h] at H; contradiction
    simp [ne]
  rw [z,mul_zero,zero_mul]

theorem terms_coeff (t : Tree) (n a b : ℕ) (h : t.valid n=true) :
    (t.terms n a).coeff b = entry (t.cuts.map (Cut.form n)).flatten a b + entry (t.cuts.map (Cut.form n)).flatten b a := by
  induction t with
  | leaf mask c =>
    simp only [Tree.terms,Tree.cuts,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
    simp only [Tree.valid,Bool.and_eq_true] at h
    rw [← sym_entry]; cases he : mask.testBit a
    · simp [Terms.coeff,no_entry _ _ _ _ h.1 he]
    · simp [project_coeff]
  | node mask l r il ir =>
    simp only [Tree.valid,Bool.and_eq_true,beq_iff_eq] at h
    simp only [Tree.terms,Tree.cuts,List.map_append,List.flatten_append,entry_append]
    specialize il h.1.2; specialize ir h.2
    rw [show ∀ x y z w : ℤ, (x+y)+(z+w)=(x+z)+(y+w) by intros; ring,← il,← ir]
    cases he : mask.testBit a
    · rw [← h.1.1,Nat.testBit_or,Bool.or_eq_false_iff] at he
      rw [off l n a he.1,off r n a he.2]; simp [Terms.coeff]
    · simp [Terms.coeff]

def Tree.stats (n dim a : ℕ) : Tree → Stats
  | .leaf b c => if b.testBit a then projectStats dim a (symForm (c.form n)) else ⟨0,0,true⟩
  | .node b l r => if b.testBit a then (l.stats n dim a).add (r.stats n dim a) else ⟨0,0,true⟩

theorem stats_spec (t : Tree) (n dim a : ℕ) : t.stats n dim a = inspect dim (t.terms n a) := by
  induction t with
  | leaf b c => simp only [Tree.stats,Tree.terms]; split <;> first | apply project_stats | rfl
  | node b l r il ir => simp only [Tree.stats,Tree.terms]; split <;> first | rw [inspect_append,il,ir] | rfl

def check (t : Tree) (n dim a p : ℕ) : Bool :=
  let v := t.stats n dim a
  v.fits && decide (v.budget < Packed.bias) && (v.code + Packed.biasCode dim == (p:ℤ))

theorem check_sound (t : Tree) (n dim a p : ℕ) (ht : t.valid n=true) (h : check t n dim a p=true) (j : Fin dim) :
    Terms.digitAt p j = entry (t.cuts.map (Cut.form n)).flatten a j + entry (t.cuts.map (Cut.form n)).flatten j a := by
  simp only [check,stats_spec,inspect,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at h
  rw [← terms_coeff t n a j ht]
  exact Terms.digit_of_terms _ _ _ h.1.1 h.1.2 h.2 j

end CutPacking
end MinimumOverlap.Certificate.Forms
