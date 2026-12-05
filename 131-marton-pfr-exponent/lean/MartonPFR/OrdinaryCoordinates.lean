import MartonPFR.ColoredSamples
import MartonPFR.RowAlgebra

open Convexity
open scoped Classical

namespace MartonPFR.Certificate
open BinaryRows

inductive OrdinaryColumn where
  | entropy (width colors : Nat) (basis : Array Nat)
  | potential (width colors : Nat) (basis : Array Nat) (output : Nat)
  | other
  deriving DecidableEq, Inhabited

structure OrdinaryValues {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]
    (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) (table : Array OrdinaryColumn) (x : Nat → ℝ) : Prop where
  entropy {j n c w} : table[j]? = some (.entropy n c w) → x j = (s.sample τ n c).center w
  potential {j n c w v} : table[j]? = some (.potential n c w v) → x j = (s.sample τ n c).pot τ w v

inductive OrdinaryEntropy where
  | empty
  | singleton (axis : Nat)
  | column (index colors : Nat) (flip : Bool) (code : CodeWitness)
  | split (basis : PairBasis) (mask : Nat) (left right : OrdinaryEntropy)

namespace OrdinaryEntropy

def raw : OrdinaryEntropy → Array Nat
  | .empty => #[]
  | .singleton i => #[2^i]
  | .column _ _ _ w => w.raw
  | .split b _ _ _ => b.top

def terms : OrdinaryEntropy → SparseRow
  | .empty | .singleton _ => []
  | .column j .. => [(j,1)]
  | .split _ _ l r => l.terms ++ r.terms

def check (table : Array OrdinaryColumn) (n src : Nat) : OrdinaryEntropy → Bool
  | .empty => true
  | .singleton k => decide (k<n)
  | .column j c b w => decide (w.valid ∧ w.width=n ∧ w.raw.size=w.canonical.size ∧
      SourceFamily.preservesTypes src c b w.positions ∧ table[j]? = some (.entropy w.positions.size c w.canonical))
  | .split b m l r => l.check table n src && r.check table n src && insideMask m b.left && outsideMask m b.right &&
      decide (b.valid ∧ b.left=l.raw ∧ b.right=r.raw ∧ b.top.size=b.left.size+b.right.size)

variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]

theorem sound (v : OrdinaryEntropy) {table : Array OrdinaryColumn} {n c : Nat} (hv : v.check table n c = true)
    (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) {x : Nat → ℝ} (val : OrdinaryValues s τ table x) :
    sparseValue v.terms x = (s.sample τ n c).center v.raw := by
  induction v with
  | empty => simp [terms,sparseValue,raw,DiagramSample.center,empty_observation,average_const]
  | singleton k =>
    have hk : k < n := of_decide_eq_true hv
    have H (i : I × Bool) : entropyOf ((s.sample τ n c).law i) #[2^k] = entropy (s.input c i k) := by
      rw [singleton_entropy]
      have E : (scalar (2^k) : (Fin n → G) → G) = (fun x => x ⟨k,hk⟩) := funext (scalar_unit ⟨k,hk⟩)
      change entropy ((independentInputs _).map _) = _
      rw [E,input_coordinate]
    simp only [terms,sparseValue,List.map_nil,List.sum_nil,DiagramSample.center,raw,H]
    simp [SourceFamily.sample,s.input_average]
  | column j dst b w =>
    obtain ⟨hw,wn,sz,ht,he⟩ := of_decide_eq_true hv
    subst n
    simpa [terms,sparseValue,raw,val.entropy he] using (s.code_center τ w hw ht sz).symm
  | split b mask l r il ir =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨hl,hr⟩,im⟩,om⟩,hb,wl,wr,sz⟩ := hv
    rw [terms,sparseValue_append,il hl,ir hr]
    change _ = (s.sample τ n c).center b.top
    have H (i : I × Bool) : entropyOf ((s.sample τ n c).law i) b.top =
        entropyOf ((s.sample τ n c).law i) b.left + entropyOf ((s.sample τ n c).law i) b.right :=
      b.disjointEntropy hb mask im om _
    simp only [DiagramSample.center,H,average_add,sz,Nat.cast_add,wl,wr]
    ring

end OrdinaryEntropy

structure OrdinaryFlagEntropy where
  base : OrdinaryEntropy
  top : OrdinaryEntropy
  output : Nat
  forward : Array (List Nat)
  backward : Array (List Nat)

def OrdinaryFlagEntropy.terms (w : OrdinaryFlagEntropy) := w.top.terms ++ scaledRow (-1) w.base.terms

def OrdinaryFlagEntropy.check (w : OrdinaryFlagEntropy) (t : Array OrdinaryColumn) (n c : Nat) : Bool :=
  w.base.check t n c && w.top.check t n c && decide
    (w.top.raw.size = w.base.raw.size+1 ∧ reconstructs (w.base.raw.push w.output) w.top.raw w.forward ∧
     reconstructs w.top.raw (w.base.raw.push w.output) w.backward)

variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]

theorem OrdinaryFlagEntropy.sound (w : OrdinaryFlagEntropy) {table : Array OrdinaryColumn} {n c : Nat}
    (hw : w.check table n c = true) (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ)
    {x : Nat → ℝ} (val : OrdinaryValues s τ table x) :
    sparseValue w.terms x = (s.sample τ n c).ent w.base.raw w.output := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨hb,ht⟩,sz,fw,bw⟩ := hw
  rw [terms,sparseValue_append,sparseValue_scale,w.base.sound hb s τ val,w.top.sound ht s τ val,
    DiagramSample.flag_center _ fw bw sz]
  push_cast
  ring

inductive OrdinaryPotential where
  | singleton (axis : Nat)
  | column (index colors : Nat) (flip : Bool) (code : FlagWitness)
  | trim (whole kept : OrdinaryFlagEntropy) (geo : ConditioningWitness) (child : OrdinaryPotential)

namespace OrdinaryPotential

def base : OrdinaryPotential → Array Nat
  | .singleton _ => #[]
  | .column _ _ _ w => w.raw
  | .trim f .. => f.base.raw

def output : OrdinaryPotential → Nat
  | .singleton k => 2^k
  | .column _ _ _ w => w.sourceOutput
  | .trim f .. => f.output

def terms : OrdinaryPotential → SparseRow
  | .singleton _ => []
  | .column j .. => [(j,1)]
  | .trim _ _ _ child => child.terms

def check (table : Array OrdinaryColumn) (n src : Nat) : OrdinaryPotential → Bool
  | .singleton k => decide (k<n)
  | .column j c b w => decide (w.valid ∧ w.width=n ∧ SourceFamily.preservesTypes src c b w.positions ∧
      table[j]? = some (.potential w.positions.size c w.canonical w.output))
  | .trim whole kept w child => whole.check table n src && kept.check table n src && child.check table n src &&
      sameRow whole.terms kept.terms && decide (w.valid ∧ w.w=whole.base.raw ∧ w.z=kept.base.raw ∧
      w.v=whole.output ∧ w.v ^^^ w.shift=kept.output ∧ child.base=kept.base.raw ∧ child.output=kept.output)

theorem sound (v : OrdinaryPotential) {table : Array OrdinaryColumn} {n c : Nat} (hv : v.check table n c = true)
    (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ)
    {x : Nat → ℝ} (val : OrdinaryValues s τ table x) :
    sparseValue v.terms x = (s.sample τ n c).pot τ v.base v.output := by
  induction v with
  | singleton k =>
    have hk : k<n := of_decide_eq_true hv
    have H (i : I × Bool) : flagCost (potential τ) ((s.sample τ n c).law i) #[] (2^k) =
        potential τ (s.input c i k) :=
      flagCost_fresh_unit _ _ _ (⟨k,hk⟩ : Fin n) (by simp [outsideMask])
    simp only [terms,sparseValue,List.map_nil,List.sum_nil,DiagramSample.pot,base,output,H]
    simp only [SourceFamily.sample,potential,average_add,average_mul,s.input_average]
    ring
  | column j dst b w =>
    obtain ⟨hw,wn,ht,he⟩ := of_decide_eq_true hv
    subst n
    simpa [terms,sparseValue,base,output,val.potential he] using (s.code_potential τ ha w hw ht).symm
  | trim whole kept w child ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨hw,hk⟩,hc⟩,he⟩,hv,wl,wk,vo,ko,cb,co⟩ := hv
    have B := (s.sample τ n c).coarsen τ ha w hv
    rw [wl,wk,ko,vo] at B
    have E := sameRow_value he x
    rw [whole.sound hw s τ val,kept.sound hk s τ val] at E
    have C := ih hc
    rw [cb,co] at C
    change sparseValue child.terms _ = (s.sample τ n c).pot τ whole.base.raw whole.output
    linarith

end OrdinaryPotential
end MartonPFR.Certificate
