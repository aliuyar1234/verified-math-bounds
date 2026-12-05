import MinimumOverlap.LeafModel
import MinimumOverlap.GramRows

namespace MinimumOverlap.Certificate.Forms
open MinimumOverlap.Certificate.Dual

def visit (n a : ℕ) (b : Bool) : List (ℕ × ℤ) :=
  if a < 2 then List.ofFn (fun i : Fin (n+1) => (i.val,(cellForm n i b).coeff a))
  else if a-2 ≤ n then [(a-2,if b then -2 else 2)] else []

private theorem coeff_append (p q : Terms) (a : ℕ) : (p++q).coeff a = p.coeff a + q.coeff a := by simp [Terms.coeff]

private theorem cell_late (n i j : ℕ) (b : Bool) : (cellForm n i b).coeff (j+2) =
    if i=j then (if b then -2 else 2) else 0 := by
  simp only [cellForm,coeff_append]
  have C : (twiceCap n i).coeff (j+2) = 0 := by
    unfold twiceCap; split_ifs <;> simp [Terms.coeff]
  rw [C]; simp [coord,Terms.coeff]

def visitDot (n a : ℕ) (b : Bool) (g : ℕ → ℤ) := ((visit n a b).map (fun p => p.2*g p.1)).sum

theorem visit_sum (n a : ℕ) (b : Bool) (g : ℕ → ℤ) :
    visitDot n a b g =
    ∑ i : Fin (n+1), (cellForm n i b).coeff a * g i := by
  unfold visitDot
  by_cases ha : a<2
  · simp only [visit,ha,ite_true,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  · obtain ⟨j,rfl⟩ : ∃ j, a=j+2 := ⟨a-2,by omega⟩
    simp only [visit,ha,ite_false,Nat.add_sub_cancel,cell_late,ite_mul,zero_mul]
    by_cases hj : j≤n
    · let k : Fin (n+1) := ⟨j,by omega⟩
      have eq (i : Fin (n+1)) : (i.val=j) ↔ i=k := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
      simp only [eq,hj,ite_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]; cases b <;> rfl
    · simp [hj,fun i : Fin (n+1) => show i.val ≠ j by omega]

def objectiveAt (m : Model) (a b : ℕ) : ℤ :=
  visitDot m.n a false fun i => visitDot m.n b true fun k => m.lag[m.n+k-i]?.getD 0

theorem objectiveAt_eq (m : Model) (a b : ℕ) : objectiveAt m a b = entry m.objective a b := by
  unfold objectiveAt
  simp only [visit_sum,Model.objective,entry,List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

def diagAt (m : Model) (a b : ℕ) : ℤ :=
  visitDot m.n a false fun i => (-m.diagonal[i]?.getD 0)*(cellForm m.n i true).coeff b

theorem diagAt_eq (m : Model) (a b : ℕ) : diagAt m a b = entry m.diagForm a b := by
  unfold diagAt; rw [visit_sum]
  simp only [Model.diagForm,entry,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  apply Finset.sum_congr rfl; intro i _; ring

def select (N a : ℕ) (g : ℕ → ℤ) := if 2 ≤ a ∧ a-2<N then g (a-2) else 0

private theorem co (i a : ℕ) (w : ℤ) : (coord i w).coeff a = if i=a then w else 0 := by simp [coord,Terms.coeff]

private theorem select_sum (N a : ℕ) (g : ℕ → ℤ) :
    (∑ i : Fin N, if i.val+2=a then g i else 0) = select N a g := by
  by_cases h : 2 ≤ a ∧ a-2<N
  · let k : Fin N := ⟨a-2,h.2⟩
    have H (i : Fin N) : i.val+2=a ↔ i=k := by
      constructor
      · intro e; apply Fin.ext; dsimp [k]; omega
      · intro e; subst i; dsimp [k]; omega
    simp [select,h,H,k]
  · have H (i : Fin N) : i.val+2 ≠ a := by omega
    simp [select,h,H]

private theorem coeff_vector (N a : ℕ) (w : ℕ → ℤ) :
    Terms.coeff (List.ofFn (fun i : Fin N => (i.val+2,w i))) a = select N a w := by
  simp only [Terms.coeff,List.map_ofFn,List.sum_ofFn,Function.comp_apply,select_sum]

private theorem wrapCoeff (n i a : ℕ) : (wrappedTerm n i).coeff a =
    (if i+2=a then 1 else 0) + (if i=0 then (if n+2=a then 1 else 0) else 0) := by
  simp only [wrappedTerm,coeff_append,Model.z,co]
  by_cases h : i=0 <;> simp [h,Terms.coeff,coord]

def wrapAt (m : Model) (a b : ℕ) : ℤ :=
  m.energy*(select m.n a (fun i => (wrappedTerm m.n i).coeff b) +
    if 0<m.n ∧ m.n+2=a then (wrappedTerm m.n 0).coeff b else 0)

private theorem wrapAt_eq (m : Model) (a b : ℕ) : wrapAt m a b = entry m.wrapForm a b := by
  simp only [Model.wrapForm,entry,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  set g := fun i : ℕ => (wrappedTerm m.n i).coeff b
  have H (i : Fin m.n) : m.energy*(wrappedTerm m.n i).coeff a*g i =
      m.energy*((if i.val+2=a then g i else 0)+(if i.val=0 ∧ m.n+2=a then g i else 0)) := by
    rw [wrapCoeff]; by_cases h : i.val=0 <;> by_cases k : m.n+2=a <;> by_cases t : i.val+2=a <;> simp [h,k,t] <;> (try split_ifs) <;> ring
  change _ = ∑ i : Fin m.n, m.energy*(wrappedTerm m.n i).coeff a*g i
  simp_rw [H,← Finset.mul_sum,Finset.sum_add_distrib,select_sum]
  unfold wrapAt; congr 2
  by_cases hn : 0<m.n
  · let k : Fin m.n := ⟨0,hn⟩
    have ek (i : Fin m.n) : i.val=0 ↔ i=k := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    by_cases ha : m.n+2=a <;> simp [ek,hn,ha,k,g]
  · have e (i : Fin m.n) : i.val ≠ 0 := by omega
    simp [hn,e]

def traceAt (m : Model) (a b : ℕ) : ℤ := -m.trace*select (m.n+1) a (fun i => if i+2=b then 1 else 0)

private theorem traceAt_eq (m : Model) (a b : ℕ) : traceAt m a b = entry m.traceForm a b := by
  simp only [Model.traceForm,entry,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Model.z,co]
  rw [traceAt,← select_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring

def extraAt (m : Model) (a b : ℕ) : ℤ :=
  m.square*select (m.n+1) a (momentWeight m.n)*select (m.n+1) b (momentWeight m.n) -
  m.linear*(unitTerm.coeff a)*select (m.n+1) b (momentWeight m.n) +
  select (m.n+1) a (fun _ => 1)*m.balance.coeff b

private theorem scaleEntry (w : ℤ) (p : Form) (a b : ℕ) : entry (scaleForm w p) a b = w*entry p a b := by
  simp [scaleForm,entry,List.map_map,Function.comp_def,mul_assoc,List.sum_map_mul_left]

def fastEntry (m : Model) (i j : ℕ) : ℤ :=
  objectiveAt m i j + diagAt m i j + wrapAt m i j + traceAt m i j + extraAt m i j -
    entry m.cutForm i j - entry m.offset i j

theorem fastEntry_eq (m : Model) (i j : ℕ) : fastEntry m i j = entry m.remainder i j := by
  simp only [fastEntry,objectiveAt_eq,diagAt_eq,wrapAt_eq,traceAt_eq,extraAt,Model.remainder,entry_append,scaleEntry]
  have h (a : ℕ) : (hTerms m.n).coeff a = select (m.n+1) a (momentWeight m.n) := coeff_vector .. 
  have z (a : ℕ) : (sumZ m.n).coeff a = select (m.n+1) a (fun _ => 1) := coeff_vector (m.n+1) a (fun _ => 1)
  have triple (x y z : Product) : entry [x,y,z] i j = x.weight*x.left.coeff i*x.right.coeff j +
      y.weight*y.left.coeff i*y.right.coeff j + z.weight*z.left.coeff i*z.right.coeff j := by simp [entry]; ring
  rw [triple,h,h,z]; ring

def shape (p : Form) (n : ℕ) : Bool := p.all fun t => t.left.all (fun s => s.1 < n) && t.right.all (fun s => s.1 < n)

theorem shape_sound (p : Form) (n : ℕ) (h : shape p n = true) : supported p n := by
  unfold shape at h
  simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h; exact h

def matchesRow (m : Model) (n i : ℕ) (w : ℤ) (A : ℕ → ℕ → ℤ) : Bool :=
  (List.range (n-i)).all fun k =>
    let j := i+k
    fastEntry m i j + fastEntry m j i == w*(A i j + A j i)

theorem nonneg_of_rows (m : Model) (n : ℕ) (w : ℕ) (A : ℕ → ℕ → ℤ)
    (ps : (toReal (fun i j : Fin n => A i j)).PosSemidef) (hs : shape m.remainder n = true)
    (hr : GramRows.consecutive (fun i => matchesRow m n i w A = true) n 0) (x : ℕ → ℝ) :
    0 ≤ value m.remainder x := by
  apply nonneg_of_matrix m.remainder (fun i j : Fin n => A i j) w (by positivity) ps (shape_sound _ _ hs) _ x
  have P (i j : Fin n) (h : i.val ≤ j.val) :
      entry m.remainder i j + entry m.remainder j i = (w:ℤ)*(A i j + A j i) := by
    have chk : matchesRow m n i w A = true := by
      simpa only [Nat.zero_add] using GramRows.consecutive_sound _ n 0 hr i i.isLt
    have K := List.all_eq_true.mp chk (j.val-i.val) (List.mem_range.mpr (by omega))
    simpa only [Nat.add_sub_of_le h,beq_iff_eq,fastEntry_eq] using K
  intro i j
  rcases le_total i.val j.val with h|h
  · exact P i j h
  · simpa only [add_comm] using P j i h

end MinimumOverlap.Certificate.Forms
