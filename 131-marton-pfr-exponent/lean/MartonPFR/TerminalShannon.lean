import MartonPFR.TerminalCoarsening

open Convexity
open scoped Classical

namespace MartonPFR

set_option maxRecDepth 8192

noncomputable section

open BinaryRows

variable {G : Type} [Fintype G] [AddCommGroup G]

theorem centered_pair (P : StdSimplex ℝ G) :
    entropyOf (powerLaw 2 P) #[3] - entropy P = ruzsaDistance P P := by
  let e : (Fin 2 → G) ≃ G × G := (finTwoArrowEquiv G)
  have he : (powerLaw 2 P).map e = independent P P := by
    ext ⟨x,y⟩
    rw [reindex_map_equiv]
    change (∏ i : Fin 2, P.weights (e.symm (x,y) i)) = P.weights x * P.weights y
    rw [Fin.prod_univ_two]
    rfl
  have hadd : (independent P P).map (fun p => p.1+p.2) = convolve P P := by
    ext z
    rw [map_weight]
    simp only [Fintype.sum_prod_type,independent,lawOfWeights_apply,convolve]
    apply Finset.sum_congr rfl
    intro x _
    have eqn (y : G) : x+y=z ↔ y=z-x := by rw [add_comm,eq_sub_iff_add_eq]
    simp_rw [eqn]
    simp
  let v : (Fin (#[3]:Array Nat).size → G) → G := fun z => z 0
  have hinj : Function.Injective v := by
    intro x y heq
    funext j
    have H : j=0 := by
      apply Fin.ext
      have hj : j.val < 1 := j.isLt
      change j.val = 0
      omega
    exact H ▸ heq
  have H := entropy_map_injective ((powerLaw 2 P).map (observation #[3])) _ hinj
  rw [← StdSimplex.map_comp] at H
  have obs : v ∘ (observation #[3] : (Fin 2 → G) → _) = (fun p : G × G => p.1+p.2) ∘ e := by
    funext x
    change scalar 3 x = x 0 + x 1
    rw [scalar,Fin.sum_univ_two]
    rfl
  rw [obs,StdSimplex.map_comp,he,hadd] at H
  unfold entropyOf ruzsaDistance
  linarith

namespace Certificate.Klstep28

def KLCoordinateCenter (k : KLCoordinate) : Option (Nat × Array Nat) :=
  match k with
  | .distance => some (2,#[3])
  | .centered n w => some (n,w)
  | _ => none

theorem coordinateCenter_value {k : KLCoordinate} {n : Nat} {w : Array Nat}
    (h : KLCoordinateCenter k = some (n,w)) (P : StdSimplex ℝ G) :
    k.value P = entropyOf (powerLaw n P) w - w.size * entropy P := by
  cases k <;> simp only [KLCoordinateCenter,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h
  · obtain ⟨rfl,rfl⟩ := h
    simpa [KLCoordinate.value] using (centered_pair P).symm
  · obtain ⟨rfl,rfl⟩ := h
    rfl

structure EntropyTerm where
  col : Nat
  witness : CodeWitness

def EntropyTerm.valid (t : EntropyTerm) : Prop :=
  t.witness.valid ∧ t.col < columns.size ∧
  (coordinateTable[t.col]?.bind KLCoordinateCenter) = some (t.witness.positions.size,t.witness.canonical) ∧
  t.witness.canonical.size = t.witness.raw.size

instance (t : EntropyTerm) : Decidable t.valid := by unfold EntropyTerm.valid; infer_instance

theorem EntropyTerm.value [Module (ZMod 2) G] (t : EntropyTerm) (h : t.valid) (P : StdSimplex ℝ G) :
    lawValuation P ⟨t.col,h.2.1⟩ =
      entropyOf (powerLaw t.witness.width P) t.witness.raw - t.witness.raw.size * entropy P := by
  have Hv := t.witness.sound h.1 (fun _ => P)
  have aux (o : Option KLCoordinate) {n : ℕ} {w : Array Nat}
      (he : o.bind KLCoordinateCenter = some (n,w)) :
      (o.getD KLCoordinate.objective).value P = entropyOf (powerLaw n P) w - w.size * entropy P := by
    cases o with
    | none => contradiction
    | some k => exact coordinateCenter_value he P
  change (coordinateTable[t.col]?.getD KLCoordinate.objective).value P = _
  rw [aux _ h.2.2.1,h.2.2.2]
  exact congrArg (fun z => z - t.witness.raw.size * entropy P) Hv.symm

structure ShannonEntry where
  row : Nat
  left : EntropyTerm
  right : EntropyTerm
  lower : EntropyTerm
  upper : EntropyTerm
  wi : Array (List Nat)
  zi : Array (List Nat)
  wl : Array (List Nat)
  zr : Array (List Nat)

def ShannonEntry.raw (s : ShannonEntry) : RowWitness :=
  ⟨s.left.witness.raw,s.right.witness.raw,s.lower.witness.raw,s.upper.witness.raw,s.wi,s.zi,s.wl,s.zr⟩

def ShannonEntry.valid (s : ShannonEntry) : Prop :=
  s.raw.valid ∧ s.left.valid ∧ s.right.valid ∧ s.lower.valid ∧ s.upper.valid ∧
  s.right.witness.width=s.left.witness.width ∧ s.lower.witness.width=s.left.witness.width ∧
  s.upper.witness.width=s.left.witness.width ∧ ∀ j : Fin columns.size,
    coefficient s.row columns[j] = (if j.val=s.left.col then (1:Int) else 0) +
      (if j.val=s.right.col then 1 else 0) - (if j.val=s.lower.col then 1 else 0) -
      (if j.val=s.upper.col then 1 else 0)

instance (s : ShannonEntry) : Decidable s.valid := by unfold ShannonEntry.valid; infer_instance

theorem ShannonEntry.holds [Module (ZMod 2) G] (s : ShannonEntry) (h : s.valid) (P : StdSimplex ℝ G) :
    0 ≤ evaluate columns (lawValuation P) s.row := by
  classical
  obtain ⟨hraw,hl,hr,hi,hu,wr,wi,wu,coef⟩ := h
  let x := lawValuation P
  have term (t : EntropyTerm) (ht : t.valid) : (∑ j : Fin columns.size, if j.val=t.col then x j else 0) =
      entropyOf (powerLaw t.witness.width P) t.witness.raw - t.witness.raw.size * entropy P := by
    have hh (j : Fin columns.size) : j.val=t.col ↔ j=⟨t.col,ht.2.1⟩ := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    simp_rw [hh]
    simpa only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] using t.value ht P
  have split (p : Prop) [Decidable p] (v : ℝ) : ((if p then (1:Int) else 0 : Int) : ℝ)*v = if p then v else 0 := by
    split_ifs <;> simp
  have H := s.raw.sound hraw (powerLaw s.left.witness.width P) (entropy P)
  dsimp only [ShannonEntry.raw] at H
  unfold evaluate
  change 0 ≤ ∑ j : Fin columns.size, (coefficient s.row columns[j] : ℝ)*x j
  simp only [coef,Int.cast_sub,Int.cast_add,sub_mul,add_mul,split,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    term _ hl,term _ hr,term _ hi,term _ hu]
  rw [wr,wi,wu]
  linarith

end Certificate.Klstep28
end
end MartonPFR
