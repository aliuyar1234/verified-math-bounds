import LonelyRunner

open MeasureTheory Set LonelyRunner

example (V : Finset ℕ) (hn : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v) :
    ∃ t : ℝ, ∀ v ∈ V, (1 + 1 / ((2:ℝ)^117 - 1)) / (2 * V.card) < distZ (v * t) :=
  lonely_runner_universal_gap V hn hp

example (V : Finset ℕ) (hn : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v) :
    (1:ℝ)/2^117 < (volume {t ∈ Icc (0:ℝ) 1 | ∀ v ∈ V, 1/(2*V.card) < distZ (v*t)}).toReal :=
  lonely_runner_uncovered_measure V hn hp

example (V : Finset ℕ) (hn : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v) (hs : SparsePairs V) :
    ∃ t : ℝ, ∀ v ∈ V, (119018:ℝ)/(100000*2*V.card) < distZ (v*t) :=
  lonely_runner_sparse_gap V hn hp hs

example (V : Finset ℕ) (hn : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v) (hs : SparsePairs V) :
    (630289:ℝ)/10^7 < (volume {t ∈ Icc (0:ℝ) 1 | ∀ v ∈ V, 1/(2*V.card) < distZ (v*t)}).toReal :=
  lonely_runner_sparse_measure V hn hp hs

#print axioms lonely_runner_universal_gap
#print axioms lonely_runner_uncovered_measure
#print axioms lonely_runner_sparse_gap
#print axioms lonely_runner_sparse_measure
