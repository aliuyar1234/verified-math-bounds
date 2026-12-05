import Polya.R2PhysicalMoments
import Polya.Bernstein.D2.Model

noncomputable section
namespace Polya.R2PlanarObstruction
open GramReplay Bernstein.D2

/-- Two radial occupation profiles, constant on cells in the variable t = |ξ|².
The reciprocal energy is 3 for the first group and 1 for the second. -/
def cellHeight (first : Bool) (j : ℕ) : ℚ :=
  let v : ℕ := if first then 3 else 1
  let base : ℚ := ((12000000 / (12000 + 101*(j+1)*v) : ℕ) : ℚ) / 1000
  let factor : ℚ := if first then
      if j < 55 then 1832428600/1844634843
      else if 200 ≤ j && j < 222 then 1738052200/1844634843 else 0
    else if 55 ≤ j && j < 120 then 11533665150/11634057319
      else if 120 ≤ j && j < 200 then 11390197800/11634057319 else 0
  factor * base

def radialMass (first : Bool) : ℚ :=
  ((List.range 222).map fun j => cellHeight first j / 120).sum

def radialEnergy (first : Bool) : ℚ :=
  ((List.range 222).map fun j => cellHeight first j * (2*j+1:ℕ) / 28800).sum

theorem profile_integrals :
    radialMass true = 31/100 ∧ radialEnergy true = 31/300 ∧
    radialMass false = 59/100 ∧ radialEnergy false = 59/100 := by decide +kernel

/-- The upper endpoint of each cell controls every angle in its two narrow sectors. -/
theorem profile_cap (first : Bool) (j : ℕ) (hj : j < 222) :
    0 ≤ cellHeight first j ∧
    cellHeight first j * (1+(101/100:ℚ)*((j+1:ℕ)/120 : ℚ)*(if first then 3 else 1)) ≤ 1 := by
  have check : [true,false].all (fun b => (List.range 222).all (fun i =>
    decide (0 ≤ cellHeight b i ∧
      cellHeight b i * (1+(101/100:ℚ)*((i+1:ℕ)/120 : ℚ)*(if b then 3 else 1)) ≤ 1))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check first (by cases first <;> simp))
    j (List.mem_range.mpr hj))

def moment (a : ℕ) : ℚ := (31/100)*(1/3)^a+59/100

private def entryQ (v : Slot) : ℚ :=
  match v.group with
  | 0 => moment v.degree
  | 1 | 2 => 0
  | _ => 1

private def probe : ℕ → ℚ
  | 0 => 1
  | 1 => -4
  | 2 => 3
  | 7 => -4/3
  | 8 => 1
  | _ => 0

private def rowQ (row : Row) : ℚ :=
  (row.map fun t => (t.2.2:ℚ)*probe t.1*probe t.2.1).sum

private def pairQ : List ℚ → List ℚ → ℚ
  | c::cs, x::xs => c*x + pairQ cs xs
  | _, _ => 0

private theorem cast_row (row : Row) :
    quadraticEntry row (fun j => (probe j : ℝ)) = (rowQ row : ℝ) := by
  induction row with
  | nil => simp [quadraticEntry,rowQ]
  | cons h t ih =>
    simp only [quadraticEntry,rowQ,List.map_cons,List.sum_cons,Rat.cast_add,
      Rat.cast_mul,Rat.cast_intCast] at *
    rw [ih]

private theorem cast_pair (cs xs : List ℚ) :
    evaluate (cs.map (fun x : ℚ => (x:ℝ))) (xs.map (fun x : ℚ => (x:ℝ))) = (pairQ cs xs : ℝ) := by
  induction cs generalizing xs with
  | nil => simp [pairQ,evaluate]
  | cons c cs ih => cases xs <;> simp [evaluate,pairQ,ih]

/-- The actual last matrix of the planar certificate, tested with the two
linear polynomials -4+3x and -4/3+x. -/
theorem planar_row_value :
    evaluate (glob26.map (quadraticEntry · (fun j => (probe j : ℝ))))
      ((globalSlots 5).map (fun v => (entryQ v : ℝ))) = -(4/75:ℝ) := by
  have check : pairQ (glob26.map rowQ) ((globalSlots 5).map entryQ) = -4/75 := by decide +kernel
  simpa only [List.map_map,Function.comp_def,cast_row,check,Rat.cast_neg,Rat.cast_div,
    Rat.cast_ofNat,neg_div] using cast_pair (glob26.map rowQ) ((globalSlots 5).map entryQ)

/-- With vanishing low momentum, two spectral masses fix all 64 physical
monomials. They violate a matrix explicitly listed in the planar program. -/
theorem physical_global_test_fails {k : ℕ} (d : DirichletFourierData 2 k)
    (zeroMomentum : ∀ j, d.A j = 0)
    (spectral : ∀ a, d.r2MassPerState * d.coords.m (fun x => x^a) = (moment a : ℝ)) :
    ∃ B ∈ model.globalTests, ¬ IsPositive B (d.r2GlobalMonomials 5) := by
  have weight (i j) : d.coords.weight i j = 0 := by simp [d.coordinate_pairing,zeroMomentum]
  have entries (v : Slot) : d.r2GlobalEntry (fun a x => x^a) v = (entryQ v : ℝ) := by
    rcases v with ⟨g,i,j,b⟩
    match g with
    | 0 => exact spectral i
    | 1 => simp [DirichletFourierData.r2GlobalEntry,entryQ,Coordinates.K,weight]
    | 2 => simp [DirichletFourierData.r2GlobalEntry,entryQ,momentumSquare,zeroMomentum]
    | g+3 => simp [DirichletFourierData.r2GlobalEntry,entryQ]
  refine ⟨glob26,?_,?_⟩
  · exact List.getElem_mem (l:=model.globalTests) (n:=26) (by decide)
  · intro pos
    have h := pos (fun j => (probe j : ℝ))
    have eq := funext entries
    rw [DirichletFourierData.r2GlobalMonomials,eq,planar_row_value] at h
    norm_num at h

/-- The occupation cap leaves room for a unit wave with the two required
gradient pairings. Here t is the squared radius and q is the squared transverse component. -/
theorem wave_room {x t q h : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (hq : q ≤ t/10^6)
    (hh : 0 ≤ h) (cap : h*(1+(101/100)*t/x) ≤ 1) :
    h*(1+(t-q)/((199/200)*x)+q/((1/200)*x)) ≤ 1 := by
  apply le_trans _ cap
  apply mul_le_mul_of_nonneg_left _ hh
  apply (mul_le_mul_iff_left₀ hx).mp
  field_simp
  linarith

/-- Only the multiplicities and the two energies enter the thirteen spectral moments. -/
theorem fails_of_two_energy_levels {k : ℕ} (d : DirichletFourierData 2 k)
    (zeroMomentum : ∀ j, d.A j = 0) (unitMass : d.r2MassPerState = 1/10000)
    (lo : Finset (Fin k)) (nlo : lo.card = 3100) (nhi : loᶜ.card = 5900)
    (energy : ∀ i, d.coords.x i = if i ∈ lo then 1/3 else 1) :
    ∃ B ∈ model.globalTests, ¬ IsPositive B (d.r2GlobalMonomials 5) := by
  apply physical_global_test_fails d zeroMomentum
  intro a
  have split := Finset.sum_add_sum_compl lo (fun i => (d.coords.x i)^a)
  have low : (∑ i ∈ lo, (d.coords.x i)^a) = lo.card * (1/3:ℝ)^a := by
    calc
      _ = ∑ _i ∈ lo, (1/3:ℝ)^a := Finset.sum_congr rfl fun i hi => by simp [energy i,hi]
      _ = _ := by simp
  have high : (∑ i ∈ loᶜ, (d.coords.x i)^a) = (loᶜ.card:ℝ) := by
    calc
      _ = ∑ _i ∈ loᶜ, (1:ℝ) := Finset.sum_congr rfl fun i hi => by
        simp [energy i,Finset.mem_compl.mp hi]
      _ = _ := by simp
  unfold Coordinates.m
  rw [← split,low,high,nlo,nhi,unitMass]
  push_cast [moment]
  ring

private theorem zero_pair (n : ℕ) (xs : List ℝ) :
    evaluate (List.replicate n 0) xs = 0 := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => cases xs <;> simp [List.replicate_succ,evaluate,ih]

/-- A slope alone cannot be required to be positive on an occupied bin. -/
theorem first_slope_fails (cash mass : ℝ) (rest : List ℝ) (hm : 0 < mass) :
    ¬ IsPositive slope0 (cash :: mass :: rest) := by
  let u := fun j : ℕ => if j = 0 then (1:ℝ) else if j = 1 then -1 else 0
  have shape : slope0.map (quadraticEntry · u) = (0:ℝ) :: (-2) :: List.replicate 102 0 := by
    norm_num [slope0,quadraticEntry,u,List.replicate_succ]
  intro pos
  have h := pos u
  rw [shape] at h
  simp only [evaluate,zero_pair,zero_mul,zero_add,add_zero] at h
  linarith

end Polya.R2PlanarObstruction
