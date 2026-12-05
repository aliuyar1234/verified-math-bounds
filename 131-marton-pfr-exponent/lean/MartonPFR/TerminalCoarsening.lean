import MartonPFR.TerminalSemantic
import MartonPFR.MarkedCodes

open Convexity
open scoped Classical

namespace MartonPFR.Certificate

theorem difference_row (c : Array Column) (i : Nat) (p q : Fin c.size)
    (h : ∀ j : Fin c.size, coefficient i c[j] = (if j=p then (1 : Int) else 0) - (if j=q then 1 else 0))
    (x : Fin c.size → ℝ) : evaluate c x i = x p - x q := by
  classical
  have E (j : Fin c.size) : (coefficient i c[j] : ℝ) * x j =
      (if j=p then x j else 0) - (if j=q then x j else 0) := by
    rw [h]
    split_ifs <;> norm_num
  unfold evaluate
  simp_rw [E,Finset.sum_sub_distrib]
  simp

namespace Klstep28

open BinaryRows

structure CoarseEntry where
  row : Nat
  fineId : Nat
  coarseId : Nat
  fine : FlagWitness
  coarse : FlagWitness
  refineBase : Array (List Nat)
  shift : List Nat

def CoarseEntry.valid (r : CoarseEntry) : Prop :=
  r.fineId < columns.size ∧ r.coarseId < columns.size ∧
  r.fine.valid ∧ r.coarse.valid ∧ r.fine.width = r.coarse.width ∧
  reconstructs r.fine.raw r.coarse.raw r.refineBase ∧
  combine r.fine.raw r.shift = r.fine.sourceOutput ^^^ r.coarse.sourceOutput ∧
  coordinateTable[r.fineId]? = some (.projection r.fine.positions.size r.fine.canonical r.fine.output) ∧
  coordinateTable[r.coarseId]? = some (.projection r.coarse.positions.size r.coarse.canonical r.coarse.output) ∧
  ∀ j : Fin columns.size, coefficient r.row columns[j] =
    (if j.val=r.fineId then (1:Int) else 0) - (if j.val=r.coarseId then 1 else 0)

instance (r : CoarseEntry) : Decidable r.valid := by unfold CoarseEntry.valid; infer_instance

theorem CoarseEntry.holds {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (r : CoarseEntry) (h : r.valid) (P : StdSimplex ℝ G) : 0 ≤ evaluate columns (lawValuation P) r.row := by
  obtain ⟨hp,hq,hf,hg,hwidth,hbase,hshift,ep,eq',he⟩ := h
  let p : Fin columns.size := ⟨r.fineId,hp⟩
  let q : Fin columns.size := ⟨r.coarseId,hq⟩
  have M (j : Fin columns.size) : coefficient r.row columns[j] =
      (if j=p then (1:Int) else 0) - (if j=q then 1 else 0) := by
    simpa only [p,q,← Fin.val_inj] using he j
  rw [difference_row columns r.row p q M]
  change 0 ≤ (coordinateTable[r.fineId]?.getD KLCoordinate.objective).value P -
    (coordinateTable[r.coarseId]?.getD KLCoordinate.objective).value P
  rw [ep,eq']
  change 0 ≤ flagCost (klProjection P) (powerLaw r.fine.positions.size P) r.fine.canonical r.fine.output -
    flagCost (klProjection P) (powerLaw r.coarse.positions.size P) r.coarse.canonical r.coarse.output
  rw [← r.fine.kl hf,← r.coarse.kl hg,← hwidth]
  let W : ConditioningWitness := ⟨r.fine.raw,r.coarse.raw,r.fine.sourceOutput,
    r.fine.sourceOutput ^^^ r.coarse.sourceOutput,r.refineBase,r.shift⟩
  have H := (W.kl ⟨hbase,hshift⟩ (powerLaw r.fine.width P) P).1
  simpa only [W,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] using H

end Klstep28
end MartonPFR.Certificate
