import Polya.BinSupport
import Polya.ReplayResult

noncomputable section
namespace Polya.GramReplay
open Polya.Bernstein

/-- Two sets of coefficient vectors individually paired with the physical
monomial moments in the Bernstein bins. -/
def localForms (m : Model) (ord : List Vector) (g : Geometry) (fs : List Factors) : List Vector × List Vector :=
  let n := m.localBasis.rows.length
  let z := List.replicate n (0:Int)
  let l := m.low.length
  let s := m.bases.length
  let coupled := fun (t j : Nat) =>
    let ff := fs.drop (3*l+t*s)
    let pair := List.zipWith (fun (b d : Vector) =>
      combine b d (if j == t then (g.scale:Int)/(if t==0 then 1 else 2) else
        (g.scale:Int)/(if t==0 then 2 else 1))
        (if j == t then g.leftScaled/(if t==0 then 1 else 2) else
          g.rightScaled/(if t==0 then 2 else 1)))
      (List.zipWith contract m.bases ff) (List.zipWith contract m.slopes ff)
    pair.foldl (fun a b => combine a b 1 1) z
  let raw := (List.range 3).map fun j =>
    (List.zipWith (fun (v : Vector) (c : Int) => v.map (·*c)) ord (g.powers[j]!).toList).foldl
      (fun a b => combine a b 1 1) z
  let adjusted := raw.zipIdx.map fun (v,j) =>
    let low := (List.zipWith contract m.low (fs.drop (j*l))).foldl (fun a b => combine a b 1 1) z
    let base := combine v low 1 g.scale
    if !g.inside then base else
      let x := if j<2 then combine base (coupled 0 j) 1 1 else base
      if 0<j then combine x (coupled 1 j) 1 1 else x
  (raw,adjusted)

theorem shell_supports (m : Model) (ord : List Vector) (g : Geometry) (fs : List Factors) :
    shell m ord g fs =
      ⟨((localForms m ord g fs).1.map (fun v=>(support m.localBasis v).2)).toArray,
       ((localForms m ord g fs).2.map (support m.localBasis)).toArray⟩ := rfl

theorem three_bins (m : Model) (ord : List Vector) (g : Geometry) (fs : List Factors) :
    (localForms m ord g fs).1.length=3 ∧ (localForms m ord g fs).2.length=3 := by
  simp [localForms]

private theorem raw_lookup (m : Model) (ord : List Vector) (g : Geometry) (fs : List Factors)
    (i : Fin 3) :
    (shell m ord g fs).direct[i.val]! =
      (support m.localBasis ((localForms m ord g fs).1[i.val]!)).2 := by
  have h := (three_bins m ord g fs).1
  rw [shell_supports]
  simp [getElem!_pos,show i.val < (localForms m ord g fs).1.length by omega]

private theorem adjusted_lookup (m : Model) (ord : List Vector) (g : Geometry) (fs : List Factors)
    (i : Fin 3) :
    (shell m ord g fs).bounds[i.val]! =
      (support m.localBasis ((localForms m ord g fs).2[i.val]!)) := by
  have h := (three_bins m ord g fs).2
  rw [shell_supports]
  simp [getElem!_pos,show i.val < (localForms m ord g fs).2.length by omega]

/-- Concrete numerical supports of any shell replay bound the sum of
the original link forms, using the same two arrays as the checker. -/
theorem local_moment_bound (m : Model) (ord : List Vector) (g : Geometry) (fs : List Factors)
    (x : Fin 3 → List ℝ) (y : Fin 3 → ℕ → ℝ) (mass vol : Fin 3 → ℝ) :
    let a := fun i : Fin 3 => (localForms m ord g fs).1[i.val]!
    let b := fun i : Fin 3 => (localForms m ord g fs).2[i.val]!
    let v := shell m ord g fs
    (∀ i, MomentBox m.localBasis (y i) (mass i) (vol i)) →
    (∀ i, Represents m.localBasis (x i) (y i)) →
    (∀ i, (a i).length=m.localBasis.rows.length ∧ (b i).length=m.localBasis.rows.length) →
    (∀ i, (support m.localBasis (a i)).1=0) →
    (0 ≤ ∑ i, (rawValue (b i) (x i)-rawValue (a i) (x i))) →
    m.localBasis.scale*(∑ i, rawValue (a i) (x i)) ≤ ∑ i : Fin 3, (v.direct[i.val]!:ℝ)*mass i ∧
    m.localBasis.scale*(∑ i, rawValue (a i) (x i)) ≤ (∑ i : Fin 3, (v.bounds[i.val]!.1:ℝ)*vol i)+
       ∑ i : Fin 3, (v.bounds[i.val]!.2:ℝ)*mass i := by
  dsimp only
  intro box rep sizes fixed pos
  simp_rw [raw_lookup,adjusted_lookup]
  exact bin_support m.localBasis _ _ x y mass vol box rep sizes fixed pos

end Polya.GramReplay
