import CoveringSystems.SavingLaneIncrement
import CoveringSystems.SavingSparseBook

namespace CoveringSystems.SavingLedger.PackedLanes.Batch
open Arithmetic RoughStage RoughStage.WordCounts ProfileCell ProfileCell.Sparse Census.Summary DivisorModel

/-- The same cell schema holds either one scalar row or whole columns. -/
def atRow (c : Cell) (i : Nat) : Cell := ⟨laneAt c.gain i,fun v j=>laneAt (c.jet v j) i⟩

def moved (r : Links) (c : Cell) : Cell := ⟨r.apply c.gain,fun v j=>r.apply (c.jet v j)⟩

theorem moved_at (r : Links) (c : Cell) (i : Nat) (room : r.children<2^256) (seen : 0<r.tag i) :
    atRow (moved r c) i=atRow c (r.tag i-1) := by
  unfold atRow moved; congr 1
  · exact r.field room _ i seen
  · exact funext (fun v => funext (fun j=>r.field room _ i seen))

/-- The prefix and suffix are selected in whole 256-bit fields. -/
def splice (n x y : Nat) := x%(2^256)^n + ((2^256)^n)*(y/(2^256)^n)

theorem splice_at (n x y i : Nat) : laneAt (splice n x y) i = if i<n then laneAt x i else laneAt y i := by
  let B:=2^256
  have pos : 0<B := by decide
  have lower (x : Nat) (hi : i<n) : digit B (x%B^n) i=digit B x i := by
    have range : n=i+((n-i-1)+1) := by omega
    unfold digit
    rw [show B^n=B^i*(B^(n-i-1)*B) by conv => lhs;rw [range,Nat.pow_add,Nat.pow_succ],
      Nat.mod_mul_right_div_self,Nat.mod_mul_left_mod]
  by_cases inside : i<n
  · rw [ite_eq_left inside]
    change digit B _ i=digit B x i
    rw [←lower (splice n x y) inside,←lower x inside]
    unfold splice; change digit B ((x%B^n+B^n*(y/B^n))%B^n) i=_
    rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
  · rw [ite_eq_right inside]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show n≤i by omega)
    unfold splice laneAt digit; rw [Nat.pow_add, ←Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos pos),
      Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos pos)),Nat.zero_add,Nat.div_div_eq_div_mul]

def overlay (n : Nat) (x y : Cell) : Cell := ⟨splice n x.gain y.gain,fun v j=>splice n (x.jet v j) (y.jet v j)⟩

theorem overlay_at (n : Nat) (x y : Cell) (i : Nat) :
    atRow (overlay n x y) i=if i<n then atRow x i else atRow y i := by
  by_cases before : i<n <;> simp only [before,ite_true,ite_false,atRow,overlay,splice_at]

def guardedMoves (r : Links) (old fallback : Cell) := overlay r.parents (moved r old) fallback

theorem guardedMoves_at (r : Links) (old fallback : Cell) (i : Nat) (room : r.children<2^256)
    (seen : i<r.parents → 0<r.tag i) :
    atRow (guardedMoves r old fallback) i = if i<r.parents then atRow old (r.tag i-1) else atRow fallback i := by
  unfold guardedMoves; rw [overlay_at];split
  · exact moved_at r old i room (seen (by assumption))
  · rfl

def collect (depth : Nat) (f : Nat → Nat) := balanced 256 f 0 depth

theorem collect_at {depth i : Nat} (f : Nat → Nat) (idx : i<2^depth) (small : ∀ j, j<2^depth → f j<2^256) :
    laneAt (collect depth f) i=f i := by
  unfold collect; rw [balanced_eq]; simp only [Nat.zero_add]; exact digit_encode (by decide) idx small

def collectCells (depth : Nat) (cells : Nat → Cell) : Cell :=
  ⟨collect depth (fun i=>(cells i).gain),fun v j=>collect depth (fun i=>(cells i).jet v j)⟩

def smallCell (c : Cell) := c.gain<2^256 ∧ ∀ v j, c.jet v j<2^256

theorem atRow_small (c : Cell) (i : Nat) : smallCell (atRow c i) :=
  ⟨Nat.mod_lt _ (by decide),fun _ _=>Nat.mod_lt _ (by decide)⟩

theorem collectCells_at {depth i : Nat} (cells : Nat → Cell) (idx : i<2^depth)
    (small : ∀ j, j<2^depth → smallCell (cells j)) : atRow (collectCells depth cells) i=cells i := by
  unfold collectCells atRow; rw [collect_at _ idx (fun j hj=>(small j hj).1)]
  have jets : (fun v j=>laneAt (collect depth (fun t=>(cells t).jet v j)) i)=(cells i).jet :=
    funext (fun v=>funext (fun j=>collect_at _ idx (fun t ht=>(small t ht).2 v j)))
  rw [jets]

def tariff (s : Params) (key : Key) :=
  let first:=13224/s.p;let second:=13224/s.p^2
  let lo:=lowCount key.cut (get key.counts)
  let hi:=highCount key.cut key.height first s.surplus (get key.counts)
  scaledRates s.p s.a ⟨word s.p key.height (hi first) (hi second),W⟩ (pool s.p key.height (lo first) (lo second))

def debitFits (s : Params) (key : Key) :=
  let lo:=lowCount key.cut (get key.counts)
  decide (missing s.p (lo (13224/s.p)) (lo (13224/s.p^2))≤key.height*s.p^2)

def localEarn (s : Params) (key : Key) (label j : Nat) :=
  inc s.p s.a key.height label (highCount key.cut key.height (13224/s.p) s.surplus (get key.counts)) j

theorem gain_cost {s : Params} {key : Key} (child : Nat → Cell) (ok : debitFits s key=true) :
    (offer s labels key child).gain = step (2^64) (tariff s key) (child 0).gain
      (positives s.p (fun e=>(child e).gain) 0 s.terms) (replyWord s.p ((child 0).jet s.rank)) := by
  have yes := of_decide_eq_true ok
  unfold offer Sparse.cell natGain; dsimp only
  rw [ite_eq_left yes]; rfl

theorem jet_cost {s : Params} {key : Key} (labels : Nat → Nat) (child : Nat → Cell) {v j : Nat}
    (used : key.requests.testBit v=true) (short : j<2) :
    (offer s labels key child).jet v j = localEarn s key (labels v) j + FixedLaw.lower s.p s.a s.terms (fun e=>(child e).jet v j) := by
  simp only [offer,Sparse.cell,used,ite_true,Nat.min_eq_left (by omega : j≤1)];rfl

end CoveringSystems.SavingLedger.PackedLanes.Batch
