import AmbidextrousSofa.Radix

namespace AmbidextrousSofa.Radix

/-- A check is carried with the arithmetic proof for its exact row bank. -/
structure Checked (bank : Bank) where
  serial : Nat
  data : Record
  passed : data.passes bank=true

/-- An assignment to the actual LP columns and the coefficients of its objective.
The final inequality accounts for the model's grid, the affine constant and the
outward rounding of the objective. -/
def RowInstance (bank : Bank) (r : Record) (quantity : ℝ) : Prop :=
  ∃ (x : Fin r.bounds.length → ℝ) (f : Fin r.bounds.length → Int) (scale : ℝ),
    0 < scale ∧ (∀ i, (r.bounds.get i).1 ≤ x i ∧ x i ≤ (r.bounds.get i).2) ∧
    selectedRows bank (Row.holds x) r.count r.blob ∧ repr r.bounds.length f=r.objective.code ∧
    (∀ i, |f i| ≤ r.objective.cap) ∧
    scale*quantity ≤ r.objective.rhs+(∑ i, (f i:ℝ)*x i)-(r.limit:ℝ)

theorem Checked.bound {bank : Bank} (r : Checked bank) {q : ℝ} (h : RowInstance bank r.data q) : q ≤ 0 := by
  obtain ⟨x,f,s,hs,hb,hr,hf,hc,hq⟩ := h
  have he := check_sound bank r.data.bounds hb r.data.count r.data.blob r.data.objective
    r.data.expected r.data.limit hr f hf hc r.passed
  exact nonpos_of_mul_nonpos_right (hq.trans (sub_nonpos.mpr he)) hs

/-- The angular grid and integration grid used to build the rows at an event. -/
structure Grid where
  level : Nat
  cells : Nat

def Grid.angleIds (g : Grid) : List Nat :=
  let half := if g.level=0 then [0,2,4,8,12,17,20,23] else [0,1,2,3,4,6,8,10,12,15,17,19,21,23]
  (List.range 48).filter fun i => g.level=2 || half.contains i || half.contains (47-i)

def Grid.key (g : Grid) (region form : Nat) : Nat :=
  if region=64 then form else
  let cuts := [0,2,4,7,10,13,16,17]
  let m := cuts.getD (region/8) 0
  let e := cuts.getD (region%8) 0
  let left := g.angleIds.filter fun i => i<48-m
  let right := g.angleIds.filter fun i => m≤i && i<48-e
  (left++right.map (48+·)).getD form 96

structure Update (bank : Bank) where
  grid : Grid
  proof : Checked bank

/-- The key is the physical pair (side, inclination) in the two-turn models
and the scalar-form index in the core. -/
def Update.residual {bank} (u : Update bank) (v : Nat → ℝ) : ℝ :=
  let r := u.proof.data
  (r.sign:ℝ)*(v (u.grid.key r.region r.form)-r.endpoint)

inductive Branches (bank : Bank) where
  | terminal (grid : Grid) (r : Checked bank)
  | contract (us : List (Update bank)) (next : Branches bank)
  | split (key : Nat) (cut : Int) (left right : Branches bank)

def Branches.realized {bank} (v : Nat → ℝ) : Branches bank → Prop
  | .terminal _ r => RowInstance bank r.data 1
  | .contract us next =>
    (∀ u ∈ us, RowInstance bank u.proof.data (u.residual v)) ∧
      ((∀ u ∈ us, u.residual v ≤ 0) → next.realized v)
  | .split key cut left right =>
    (v key ≤ cut → left.realized v) ∧ ((cut:ℝ) ≤ v key → right.realized v)

theorem Branches.inconsistent {bank} (t : Branches bank) (v : Nat → ℝ) : ¬t.realized v := by
  induction t with
  | terminal _ r =>
    intro h
    exact (not_le_of_gt (show (0:ℝ)<1 by norm_num)) (r.bound h)
  | contract us next ih =>
    rintro ⟨h,hnext⟩
    exact ih (hnext (fun u hu => u.proof.bound (h u hu)))
  | split k cut l r hl hr =>
    rintro ⟨a,b⟩
    rcases le_total (v k) (cut:ℝ) with h | h
    · exact hl (a h)
    · exact hr (b h)

def Branches.size {bank} : Branches bank → Nat × Nat
  | .terminal _ _ => (1,1)
  | .contract us t => (t.size.1,us.length+t.size.2)
  | .split _ _ l r => (l.size.1+r.size.1,l.size.2+r.size.2)

/-- The scan checks that every arithmetic comparison occurs once, in its original order. -/
def updateScan {bank} (k : Nat) (us : List (Update bank)) : Option Nat :=
  us.foldlM (fun j u => if j=u.proof.serial then some (j+1) else none) k

def Branches.scan {bank} : Branches bank → Nat → Option Nat
  | .terminal _ r, k => if r.serial=k then some (k+1) else none
  | .contract us t, k => (updateScan k us).bind t.scan
  | .split _ _ l r, k => (l.scan k).bind r.scan

end AmbidextrousSofa.Radix
