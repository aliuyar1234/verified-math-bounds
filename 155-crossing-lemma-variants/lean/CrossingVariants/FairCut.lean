import CrossingVariants.DrawingModel

namespace CrossingVariants

/-- Parity of the number of red endpoints. For a two-vertex edge this
is true precisely when the endpoints receive different colors. -/
def cutBit : (n : Nat) → Mask n → Mask n → Bool
  | 0, _, _ => false
  | n+1, (a,w), (b,s) => (a && b) ^^ cutBit n w s

def signBit (b : Bool) : Q := if b then -1 else 1

theorem sign_xor (x y : Bool) : signBit (x ^^ y) = signBit x * signBit y := by
  cases x <;> cases y <;> decide +kernel

theorem cut_character_mean (n : Nat) (w : Mask n) :
    expect (1/2) n (fun s => signBit (cutBit n w s)) = if size n w = 0 then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    have neg := expect_linear (1/2) (-1) 0 n (fun s => signBit (cutBit n w s)) (fun _ => 0)
    simp only [Rat.zero_mul,Rat.add_zero] at neg
    cases a
    · simp only [expect,cutBit,Bool.false_and,Bool.false_xor,size,ite_false,Bool.false_eq_true,Nat.add_zero,ih,mix]; grind
    · simp only [expect,cutBit,Bool.true_and,sign_xor,show signBit false = 1 by rfl,
        show signBit true = -1 by rfl,Rat.one_mul,neg,size,ite_true,mix]; grind

theorem cut_join (n : Nat) (w v s : Mask n) (h : disjoint n w v) :
    cutBit n (joinMask n w v) s = (cutBit n w s ^^ cutBit n v s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w; obtain ⟨b,v⟩ := v; obtain ⟨c,s⟩ := s
    obtain ⟨hh,ht⟩ := h
    cases a <;> cases b <;> cases c <;> simp [joinMask,cutBit,ih w v s ht] at * <;> grind

private theorem mean_add (n : Nat) (f g : Mask n → Q) :
    expect (1/2) n (fun s => f s+g s) = expect (1/2) n f+expect (1/2) n g := by
  simpa using expect_linear (1/2) 1 1 n f g

theorem cut_edge_mean (w : Mask n) (h : size n w = 2) :
    expect (1/2) n (fun s => oneIf (cutBit n w s)) = 1/2 := by
  have eq (s) : oneIf (cutBit n w s) = (1/2 : Q)*1+(-1/2)*signBit (cutBit n w s) := by
    cases cutBit n w s <;> decide +kernel
  simp only [eq,expect_linear,expect_const,cut_character_mean,h]; decide +kernel

theorem cut_conflict_mean (w v : Mask n) (hw : size n w = 2) (hv : size n v = 2)
    (dis : disjoint n w v) :
    expect (1/2) n (fun s => oneIf (cutBit n w s && cutBit n v s)) = 1/4 := by
  have eq (s) : oneIf (cutBit n w s && cutBit n v s) =
      ((1/4 : Q)*1+(-1/4)*signBit (cutBit n w s))+
      ((-1/4)*signBit (cutBit n v s)+(1/4)*signBit (cutBit n (joinMask n w v) s)) := by
    rw [cut_join n w v s dis]; cases cutBit n w s <;> cases cutBit n v s <;> decide +kernel
  simp only [eq,mean_add,expect_linear,expect_const,cut_character_mean,size_disjoint_join _ _ _ dis,hw,hv]; decide +kernel

def cutLine (l : Line) : Line := ⟨2*l.a,4*l.b⟩

/-- Classification of actual color cuts as members of the bipartite family. -/
def BipartiteCuts {S : DrawingClass} (F : DrawingSemantics S) (B : DrawingClass) :=
  ∀ {n m X} (d : S n m X), let P := F.presentation d
    ∀ s, let ys := P.edges.filter fun e => cutBit P.dimension (P.endpoints e) s
      B n ys.length (numberX P.crosses ys)

theorem fair_cut {S B l} (F : DrawingSemantics S) (C : BipartiteCuts F B)
    (line : Valid B l) : Valid S (cutLine l) := by
  intro n m X d
  let P := F.presentation d
  let bit := fun e s => cutBit P.dimension (P.endpoints e) s
  let pairs := crossPairs P.crosses P.edges
  have point (s : Mask P.dimension) := line (C d s)
  change ∀ s, l.a*((P.edges.filter (fun e => bit e s)).length : Q)-l.b*n ≤
    numberX P.crosses (P.edges.filter fun e => bit e s) at point
  have edge (s : Mask P.dimension) : ((P.edges.filter fun e => bit e s).length : Q) =
      total P.edges (fun e => oneIf (bit e s)) := by rw [indic_count,List.countP_eq_length_filter]
  have cross (s : Mask P.dimension) : numberX P.crosses (P.edges.filter fun e => bit e s) =
      total pairs (fun c => oneIf (bit c.1 s && bit c.2 s)) := by
    rw [numberX,pairs_filter,indic_count,List.countP_eq_length_filter]
  have ex := expect_mono (p := (1/2 : Q)) (by decide +kernel) (by decide +kernel) P.dimension point
  simp only [edge,cross,Rat.sub_eq_add_neg,← Rat.neg_mul,expect_linear,expect_const,expect_total] at ex
  have ea := total_congr P.edges (fun e he => cut_edge_mean (P.endpoints e) (P.two e he))
  have xa := total_congr pairs (fun c hc => cut_conflict_mean (P.endpoints c.1) (P.endpoints c.2)
    (P.two _ (pair_mem hc).1) (P.two _ (pair_mem hc).2.1)
    (P.foreign _ (pair_mem hc).1 _ (pair_mem hc).2.1 (pair_mem hc).2.2))
  change total P.edges _ = _ at ea
  dsimp only [bit] at ex
  rw [ea,xa,total_const,total_const] at ex
  have em : (P.edges.length : Q) = m := F.edgeCount d
  have xc : (pairs.length : Q) = X := F.crossingCount d
  change 2*l.a*m-4*l.b*n ≤ X; grind
end CrossingVariants
