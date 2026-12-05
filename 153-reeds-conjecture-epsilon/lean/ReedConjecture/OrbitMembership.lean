import ReedConjecture.Partition
namespace Reed.Six

private def step (t : Nat × Bool) (o : Nat) : Nat × Bool :=
  (t.1 ||| o, t.2 && (t.1 &&& o == 0) && (o != 0))

private theorem priorOK (os : List Nat) (a : Nat × Bool)
    (h : (os.foldl step a).2 = true) : a.2 = true := by
  induction os generalizing a with
  | nil => exact h
  | cons o os ih =>
    have ok := ih (step a o) h
    simp [step] at ok
    exact ok.1.1

private theorem counting (os : List Nat) (a : Nat × Bool) (j : Nat)
    (h : (os.foldl step a).2 = true) :
    ((os.foldl step a).1.testBit j).toNat = (a.1.testBit j).toNat + os.countP (fun o => o.testBit j) := by
  induction os generalizing a with
  | nil => simp
  | cons o os ih =>
    have ok := priorOK os (step a o) h
    simp only [step,Bool.and_eq_true,beq_iff_eq] at ok
    have mask := congrArg (fun m : Nat => m.testBit j) ok.1.2
    simp only [Nat.testBit_and,Nat.zero_testBit] at mask
    simp only [List.foldl_cons]
    rw [ih (step a o) h]
    simp only [step,Nat.testBit_or,List.countP_cons]
    cases ha : a.1.testBit j <;> cases ho : o.testBit j <;> simp_all <;> omega

/-- Precisely one of the computed orbit sets contains each labelled six-vertex graph. -/
theorem exactly_one (m : Fin 32768) :
    (representatives.map orbit).countP (fun o => o.testBit m.val) = 1 := by
  let os := representatives.map orbit
  have b : partitionCheck os = true := orbit_partition.2
  change ((os.foldl step (0,true)).2 && ((os.foldl step (0,true)).1 == fullCube)) = true at b
  simp only [Bool.and_eq_true,beq_iff_eq] at b
  have h := counting os (0,true) m.val b.1
  rw [b.2] at h
  simpa only [fullCube,Nat.testBit_two_pow_sub_one,m.isLt,decide_true,Bool.toNat_true,
    Nat.zero_testBit,Bool.toNat_false,Nat.zero_add] using h.symm
end Reed.Six
