import CoveringSystems.SavingProfileHistory

namespace CoveringSystems.SavingLedger.ProfileCell
open DivisorModel RoughStage Census.Summary FarBand

private theorem col_agrees {p r h : Nat} {f g : Nat → Nat} (agree : ∀ m,m≤13224/p → f m=g m) (i : Nat) :
    col p h r f i=col p h r g i := by
  have second : 13224/p^2≤13224/p := by rw [Nat.pow_two,←Nat.div_div_eq_div_mul]; exact Nat.div_le_self ..
  unfold col; rw [agree _ (Nat.div_le_self ..),agree _ (Nat.le_trans (Nat.div_le_self ..) second)]

private theorem inc_agrees {p a r h : Nat} {f g : Nat → Nat} (agree : ∀ m,m≤13224/p → f m=g m) (i : Nat) :
    inc p a h r f i=inc p a h r g i := by
  unfold inc; rw [show col p h r f=col p h r g from funext (col_agrees agree)]

private theorem gain_agrees {p a h k rank : Nat} {l l' u u' : Nat → Nat} (L : ∀ m,m≤13224/p → l m=l' m)
    (U : ∀ m,m≤13224/p → u m=u' m) (child : Nat → Cell) : gainCost p a h k rank l u child=gainCost p a h k rank l' u' child := by
  have S : 13224/p^2≤13224/p := by rw [Nat.pow_two,←Nat.div_div_eq_div_mul]; exact Nat.div_le_self ..
  unfold gainCost bounded; rw [L _ (Nat.le_refl _),U _ (Nat.le_refl _),L _ S,U _ S]

/-- The state only records divisor counts observable at this prime or a later prime. -/
theorem window {a k width rank : Nat} (b : PrimeStage) (big : 29≤b.prime) (depth : 60≤b.depth) (rate : b.δ=(a:Rat)/10000)
    (cap : a≤5000) (short : k≤60) (ds : List Nat) (positive : ∀ t∈ds,0<t)
    (low high : Nat → Nat) (near : ∀ m,m≤13224/b.prime → low m≤upTo ds m ∧ upTo ds m≤high m)
    (labels : Nat → Nat) (lp : ∀ i,i<width → 0<labels i) (index : rank<width) (label : labels rank≤b.prime)
    (bs : List PrimeStage) (child : Nat → Cell) (children : ∀ e,e≤k → Valid labels width bs (extend b.prime ds e) (child e))
    (new : Cell) (gain : new.gain≤gainCost b.prime a ds.length k rank low high child)
    (jets : ∀ i,i<width → ∀ j,j<3 → new.jet i j≤jetCost b.prime a ds.length k labels high child i j) :
    Valid labels width (b::bs) ds new := by
  let pad (f : Nat → Nat) (m : Nat) := if m≤13224/b.prime then f m else upTo ds m
  have eq (f : Nat → Nat) (m : Nat) (le : m≤13224/b.prime) : pad f m=f m := ite_eq_left le
  refine one b big depth rate cap short ds positive (pad low) (pad high) ?_ labels lp index label bs child children new ?_ ?_
  · intro m _; unfold pad; split
    · exact near m (by assumption)
    · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · rwa [gain_agrees (eq low) (eq high)]
  · intro i idx j layer; unfold jetCost; rw [inc_agrees (eq high)]; exact jets i idx j layer

/-- A universal height word can be used after a refined child leaves its table. -/
def broadCell (g : Grid) (row : Columns) (h : Nat) : Cell := ⟨g.gain row.gains h,fun _ j => g.jet (row.jet j) h⟩

theorem broad_valid {g : Grid} {row : Columns} {bs : List PrimeStage} {p : Nat} (V : Broad.Valid g bs p row)
    (labels : Nat → Nat) (width : Nat) (wide : ∀ i,i<width → 29≤labels i) (ds : List Nat) (R : Regular p ds) :
    Valid labels width bs ds (broadCell g row ds.length) := by
  refine ⟨Broad.gain_lookup V.1 ds R,?_⟩
  intro j hj l hl
  have one : 0<ds.length := by have := R.unit; cases ds <;> simp_all
  have B:=Broad.jet_lookup (l:=ds.length) (h:=ds.length) (d:=1) (V.2 l hl) (wide j hj) ds R (Nat.le_refl _) (by simp)
  simp only [Nat.mul_one] at B
  exact Rat.le_of_mul_le_mul_right B (Rat.natCast_pos.mpr one)

def Known (count : Nat → Nat) (cut height : Nat) (ds : List Nat) := ds.length=height ∧ ∀ m,m≤cut → upTo ds m=count m

theorem Known.restrict {count : Nat → Nat} {cut h ds} (state : Known count cut h ds) {next : Nat} (smaller : next≤cut) : Known count next h ds :=
  ⟨state.1,fun m hm => state.2 m (Nat.le_trans hm smaller)⟩

theorem Known.child {count : Nat → Nat} {cut h ds} (state : Known count cut h ds) {next p : Nat}
    (smaller : next≤cut) (new : next<p) (pos : ∀ d∈ds,0<d) (e : Nat) : Known count next (h*(e+1)) (extend p ds e) := by
  refine ⟨by rw [length_extend,state.1],?_⟩
  intro m hm
  have pp : 0<p := by omega
  induction e with
  | zero => exact state.2 m (by omega)
  | succ e ih =>
    have power:=Nat.pow_le_pow_right pp (by omega : 1≤e+1)
    rw [Nat.pow_one] at power
    rw [upTo_step ds _ _ _ pp,ih,Nat.div_eq_of_lt (by omega : m<p^(e+1)),no_small_at_zero pos,Nat.add_zero]

end CoveringSystems.SavingLedger.ProfileCell
