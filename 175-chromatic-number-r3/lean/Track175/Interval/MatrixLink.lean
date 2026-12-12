module

public import Track175.Interval.Matrices
public import Track175.Interval.Guard
public import Track175.ShellTrace

@[expose] public section

namespace Track175.Interval.Exact
open Words ScalarBook Gram Record Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def net (l i j : ℕ) :=
  ScalarBook.factor l * (rowAt (degreeMatrix l) i j - rowAt (parityMatrix l) i j)

def coef (A i j : ℕ) : ℤ := (digit A (i+22*j):ℤ) - J

def mat (l : ℕ) := matrices[l]?.getD 0

def consistent (l A : ℕ) : Bool :=
  small 461 49 A && (List.range m).all (fun i =>
    decide (((List.range m).map fun j => coef A i j).sum = 0) &&
    (List.range m).all (fun j => decide (coef A i j = coef A j i ∧
      (i < 20 → j < 20 → coef A i j = net l i j))))

theorem matrices_len : matrices.length = 135 := by decide +kernel

theorem parity_edge : (List.range 135).all (fun l =>
    (List.range 20).all (fun i => decide (rowAt (parityMatrix l) i 19 = 0))) = true := by
  decide +kernel

private theorem group0 : (List.range' 0 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group5 : (List.range' 5 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group10 : (List.range' 10 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group15 : (List.range' 15 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group20 : (List.range' 20 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group25 : (List.range' 25 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group30 : (List.range' 30 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group35 : (List.range' 35 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group40 : (List.range' 40 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group45 : (List.range' 45 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group50 : (List.range' 50 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group55 : (List.range' 55 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group60 : (List.range' 60 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group65 : (List.range' 65 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group70 : (List.range' 70 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group75 : (List.range' 75 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group80 : (List.range' 80 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group85 : (List.range' 85 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group90 : (List.range' 90 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group95 : (List.range' 95 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group100 : (List.range' 100 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group105 : (List.range' 105 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group110 : (List.range' 110 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group115 : (List.range' 115 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group120 : (List.range' 120 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group125 : (List.range' 125 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

private theorem group130 : (List.range' 130 5).all (fun l => consistent l (mat l)) = true := by
  decide +kernel

theorem matrix_link : (List.range 135).all (fun l => consistent l (mat l)) = true := by
  rw [show List.range 135 = (List.range' 0 5) ++
    (List.range' 5 5) ++
    (List.range' 10 5) ++
    (List.range' 15 5) ++
    (List.range' 20 5) ++
    (List.range' 25 5) ++
    (List.range' 30 5) ++
    (List.range' 35 5) ++
    (List.range' 40 5) ++
    (List.range' 45 5) ++
    (List.range' 50 5) ++
    (List.range' 55 5) ++
    (List.range' 60 5) ++
    (List.range' 65 5) ++
    (List.range' 70 5) ++
    (List.range' 75 5) ++
    (List.range' 80 5) ++
    (List.range' 85 5) ++
    (List.range' 90 5) ++
    (List.range' 95 5) ++
    (List.range' 100 5) ++
    (List.range' 105 5) ++
    (List.range' 110 5) ++
    (List.range' 115 5) ++
    (List.range' 120 5) ++
    (List.range' 125 5) ++
    (List.range' 130 5) by decide +kernel]
  simp only [List.all_append,group0,
    group5,
    group10,
    group15,
    group20,
    group25,
    group30,
    group35,
    group40,
    group45,
    group50,
    group55,
    group60,
    group65,
    group70,
    group75,
    group80,
    group85,
    group90,
    group95,
    group100,
    group105,
    group110,
    group115,
    group120,
    group125,
    group130,Bool.and_self]

end Track175.Interval.Exact
