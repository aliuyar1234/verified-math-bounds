import ShortestCycleCover.ThreadSwitch

namespace ShortestCycleCover.Graph

theorem three_representatives {α : Type} (ls : List α) (len : ls.length ≤ 3) (point : ∃ a, a ∈ ls) :
    ∃ a b c, ∀ x ∈ ls, x=a ∨ x=b ∨ x=c := by
  match ls with
  | [] => simp at point
  | [a] => exact ⟨a,a,a,by simp⟩
  | [a,b] => exact ⟨a,b,b,by simp⟩
  | [a,b,c] => exact ⟨a,b,c,by simp⟩
  | _::_::_::_::_ => simp at len

theorem terminal_class_bound {G : Graph} (C : G.Mask) (circ : G.Circuit C) (ls : List G.Edge)
    (sub : ∀ a ∈ ls, a ∈ G.threadRoots C) (short : ls.length ≤ 3) (some : ∃ a, a ∈ ls)
    (q t : G.Flow) (optimal : MinimizesZeros C q t) :
    G.size C ≤ 4*G.size (G.threadPrefix C ls)+(G.size C-4*zeros C t) := by
  let R := G.threadPrefix C ls
  let Q := G.collapse R
  let left := surviving C R
  obtain ⟨x,hx⟩ := some
  obtain ⟨fix,on⟩ := root_properties (sub x hx)
  have alive : 0<G.size left := (G.size_positive_iff _).mpr ⟨x,by simp [left,R,threadPrefix_left,fix,on,hx]⟩
  have inside : Submask R C := fun _ h => ((Bool.and_eq_true _ _).mp h).1
  have ec := circuit_even (circuit_after_contraction G C R circ inside alive)
  let f := projectFlow R q
  obtain ⟨a,b,c,colors⟩ := three_representatives ls short ⟨_,hx⟩
  have three (i : G.Edge) (hi : left i=true) : label f i=label f a ∨ label f i=label f b ∨ label f i=label f c := by
    have mem : G.threadRoot i ∈ ls := by
      change surviving C (G.threadPrefix C ls) i=true at hi; rw [threadPrefix_left] at hi
      exact of_decide_eq_true (((Bool.and_eq_true _ _).mp hi).2)
    have eq := surviving_class_value C ls (.symm (G.threadRoot_link i)) mem f
    rcases colors _ mem with h|h|h <;> rw [h] at eq <;> simp [eq]
  obtain ⟨s,se,zero⟩ := terminal_missing (G:=Q) left ec f _ _ _ three
  obtain ⟨y,ye,_,bound⟩ := restore C R inside q s se
  have low := optimal.2 y ye
  have base := (admissible_range (circuit_even circ) optimal optimal.1).2
  change zeros (G:=Q) left s=0 at zero
  change zeros C y ≤ zeros (G:=Q) left s+G.size R at bound
  change G.size C ≤ 4*G.size R+_; omega

theorem prefix_iteration (sz : SongZhuSwitch) {G : Graph} (C : G.Mask) (circ : G.Circuit C)
    (q t : G.Flow) (optimal : MinimizesZeros C q t) (ls : List G.Edge) (nd : ls.Nodup)
    (sub : ∀ a ∈ ls, a ∈ G.threadRoots C) (some : ∃ a, a ∈ ls) :
    let Δ := G.size C-4*zeros C t
    G.size C+3*Δ ≤ 4*(2^(ls.length-3))*(G.size (G.threadPrefix C ls)+Δ) := by
  let Δ := G.size C-4*zeros C t
  let S := G.size (G.threadPrefix C ls)
  have stop (h : G.size C ≤ 4*S+Δ) : G.size C+3*Δ ≤ 4*(2^(ls.length-3))*(S+Δ) := by
    have large := Nat.mul_le_mul_right (S+Δ) (Nat.two_pow_pos (ls.length-3))
    simp only [Nat.one_mul] at large
    rw [Nat.mul_assoc]; omega
  by_cases short : ls.length ≤ 3
  · exact stop (terminal_class_bound C circ ls sub short some q t optimal)
  · obtain ⟨a,ma,small⟩ := least_class C some
    rcases switch_gap sz C circ ls sub ma small q t optimal with done|step
    · exact stop done
    · let tail := ls.erase a
      have count : tail.length=ls.length-1 := List.length_erase_of_mem ma
      have shorter : tail.length<ls.length := by omega
      have other : ∃ b, b ∈ tail := by cases h : tail with
                                        | nil => simp [h] at count; omega
                                        | cons b bs => exact ⟨b,by simp⟩
      have ih := prefix_iteration sz C circ q t optimal tail (List.erase_sublist.nodup nd)
        (fun i hi => sub i (List.mem_of_mem_erase hi)) other
      have sum := erase_prefix_size C ls nd ma
      let S' := G.size (G.threadPrefix C tail)
      change S'=S+G.size (G.threadCell C a) at sum
      change G.size (G.threadCell C a) ≤ S+Δ at step
      have inc : S'+Δ ≤ 2*(S+Δ) := by omega
      have scale := Nat.mul_le_mul_left (4*2^(tail.length-3)) inc
      have exp : ls.length-3=tail.length-3+1 := by omega
      change G.size C+3*Δ ≤ 4*2^(tail.length-3)*(S'+Δ) at ih
      change G.size C+3*Δ ≤ 4*2^(ls.length-3)*(S+Δ)
      rw [exp,Nat.pow_succ]
      exact Nat.le_trans ih (Nat.le_trans scale (Nat.le_of_eq (by grind)))
termination_by ls.length
decreasing_by exact shorter

theorem all_circuit_gain (sz : SongZhuSwitch) {G : Graph} (C : G.Mask) (circ : G.Circuit C)
    (q : G.Flow) (minTwo : ∀ v, 2≤G.wholeDegree v) (high : 1 ≤ G.highCount) :
    ∃ t : G.Flow, sameOutside C q t ∧
      4*zeros C t*LogSaving.K G.highCount+G.size C ≤ G.size C*LogSaving.K G.highCount := by
  obtain ⟨t,optimal⟩ := minimum_zeros C q
  let roots := G.threadRoots C
  have even := circuit_even circ
  obtain ⟨e,he⟩ := (G.size_positive_iff C).mp circ.1
  have h := prefix_iteration sz C circ q t optimal roots (List.filter_sublist.nodup (List.nodup_finRange _))
    (fun _ h => h) ⟨_,root_present even he⟩
  have empty : G.size (G.threadPrefix C roots)=0 := by
    unfold size; rw [List.filter_eq_nil_iff.mpr]; rfl
    intro i _; cases ci : C i with
    | false => simp [threadPrefix,ci]
    | true => simp [threadPrefix,ci,roots,root_present even ci]
  let Δ := G.size C-4*zeros C t
  change G.size C+3*Δ ≤ 4*(2^(roots.length-3))*(G.size (G.threadPrefix C roots)+Δ) at h
  rw [empty,Nat.zero_add] at h
  have form : LogSaving.K roots.length+3=4*2^(roots.length-3) := by
    by_cases large : 3≤roots.length
    · rw [LogSaving.K_formula large]; have := Nat.two_pow_pos (roots.length-3); omega
    · have opts : roots.length=0 ∨ roots.length=1 ∨ roots.length=2 := by omega
      rcases opts with eq|eq|eq <;> rw [eq] <;> decide
  rw [← form,Nat.add_mul] at h
  have cap := thread_count circ minTwo high
  have mono := Nat.mul_le_mul_right Δ (LogSaving.K_mono cap)
  have range := (admissible_range even optimal optimal.1).2
  have exactGap : Δ+4*zeros C t=G.size C := by dsimp [Δ]; omega
  have total := congrArg (fun x => x*LogSaving.K G.highCount) exactGap
  change LogSaving.K roots.length*Δ ≤ _ at mono
  exact ⟨t,optimal.1,by grind⟩

end ShortestCycleCover.Graph
