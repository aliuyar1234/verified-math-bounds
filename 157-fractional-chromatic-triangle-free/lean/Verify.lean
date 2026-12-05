import Lean
import FractionalChromatic

#check (weighted_indep_triangle_free_deg4 :
  ∀ {n : Nat} (G : SimpleGraph n), TriangleFree G → (∀ v : Fin n, degree G v ≤ 4) →
    ∀ w : Fin n → Nat, ∃ I : List (Fin n), I.Nodup ∧ IsIndep G I ∧
      8018 * weightSum w I ≥ 2323 * weightSum w (List.finRange n))

#check (weighted_indep_triangle_free_deg5 :
  ∀ {n : Nat} (G : SimpleGraph n), TriangleFree G → (∀ v : Fin n, degree G v ≤ 5) →
    ∀ w : Fin n → Nat, ∃ I : List (Fin n), I.Nodup ∧ IsIndep G I ∧
      31899 * weightSum w I ≥ 8240 * weightSum w (List.finRange n))

#check (weighted_indep_triangle_free_table :
  ∀ {d p q n : Nat}, (d,p,q) ∈ FractionalChromatic.Quadrature.table →
    ∀ G : SimpleGraph n, TriangleFree G → (∀ v : Fin n, degree G v ≤ d) →
      ∀ w : Fin n → Nat, ∃ I : List (Fin n), I.Nodup ∧ IsIndep G I ∧
        p * weightSum w I ≥ q * weightSum w (List.finRange n))

example : FractionalChromatic.Quadrature.table =
    [(4,34516,10000), (5,38713,10000), (6,42674,10000), (7,46454,10000),
     (8,50087,10000), (9,53600,10000), (10,57010,10000), (11,60332,10000),
     (12,63577,10000), (13,66754,10000), (14,69870,10000), (15,72931,10000),
     (16,75942,10000)] := rfl

open FractionalChromatic.Quadrature in
example : mesh = 3298534883328 := by decide +kernel

open FractionalChromatic.Quadrature in
example : ∃ N : Nat, 2 ≤ N ∧ (2323 : Rat)/8018 < RSum 4 N ∧ (8240 : Rat)/31899 < RSum 5 N ∧
    ∀ d p q : Nat, (d,p,q) ∈ table → (q : Rat)/p < RSum d N :=
  ⟨mesh, by decide +kernel, degree_four_grid, degree_five_grid, degree_table_grid⟩

#check (c13_triangle_free : TriangleFree c13_1_5)
#check (c13_regular : ∀ v : Fin 13, degree c13_1_5 v = 4)
#check (c13_indep_upper : ∀ I : List (Fin 13), I.Nodup → IsIndep c13_1_5 I → I.length ≤ 4)
#check (c13_indep_four : ([0,2,4,6] : List (Fin 13)).Nodup ∧ IsIndep c13_1_5 [0,2,4,6] ∧
    ([0,2,4,6] : List (Fin 13)).length = 4)
#check (c13_universal_lower : ∀ p q : Nat,
    (∀ {n : Nat} (G : SimpleGraph n), TriangleFree G → (∀ v, degree G v ≤ 4) →
      ∀ w : Fin n → Nat, ∃ I, I.Nodup ∧ IsIndep G I ∧
        q * weightSum w (List.finRange n) ≤ p * weightSum w I) → 13*q ≤ 4*p)
#check (degree_four_strict_threshold : (8018 : Rat)/2323 < 7/2)

open GirthSeven in
#check (integral_q₃ : integral01 (power q₃ 4) =
    (50140097512491670794133 : Rat) / 162701549018239795200000)
open GirthSeven in
#check (marginal_gt : (200 : Rat)/649 < integral01 (power q₃ 4))

#print axioms weighted_indep_triangle_free_deg4
#print axioms weighted_indep_triangle_free_deg5
#print axioms weighted_indep_triangle_free_table
#print axioms degree_four_strict_threshold
#print axioms c13_triangle_free
#print axioms c13_regular
#print axioms c13_indep_upper
#print axioms c13_indep_four
#print axioms c13_universal_lower
#check (GirthSeven.reciprocal_lt : 1 / GirthSeven.integral01 (GirthSeven.power GirthSeven.q₃ 4) < (649 : Rat)/200)
#print axioms GirthSeven.reciprocal_lt
#print axioms GirthSeven.integral_q₃
#print axioms GirthSeven.marginal_gt

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut proofs : Nat := 0
  let mut mods : NameSet := {}
  for (name, info) in env.constants.toList do
    let owner := match env.getModuleIdxFor? name with
      | some index => env.header.moduleNames[index.toNat]!
      | none => env.mainModule
    unless owner.getRoot == `FractionalChromatic || owner == env.mainModule do continue
    mods := mods.insert owner
    if let .axiomInfo _ := info then throwError "Unexpected project assumption {name}"
    for dep in ← collectAxioms name do
      unless allowed.contains dep do throwError "Unexpected dependency {dep} in {name}"
    count := count + 1
    if let .thmInfo _ := info then proofs := proofs + 1
  if count == 0 || proofs == 0 then throwError "Empty project audit"
  logInfo m!"Audited {count} declarations including {proofs} theorems across {mods.size} declaration-bearing modules."
