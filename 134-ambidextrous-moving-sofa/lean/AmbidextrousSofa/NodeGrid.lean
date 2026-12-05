import AmbidextrousSofa.Dirichlet
import AmbidextrousSofa.Routing
import AmbidextrousSofa.ActiveWitness

namespace AmbidextrousSofa.Ordered
open Set

def nodeTag (N k : ℕ) : Fin (N+1) ⊕ Fin (N+1) :=
  if h : k<N+1 then .inl ⟨k,h⟩
  else if h : k-(N+1)<N+1 then .inr ⟨k-(N+1),h⟩ else .inl 0

def nodeFn {N : ℕ} (a b : Fin (N+1) → ℝ) (k : ℕ) := Sum.elim a b (nodeTag N k)

@[simp] theorem nodeTag_neg {N : ℕ} (i : Fin (N+1)) : nodeTag N i.val = .inl i := by
  simp [nodeTag,i.isLt]

@[simp] theorem nodeTag_pos {N : ℕ} (i : Fin (N+1)) : nodeTag N (N+1+i.val) = .inr i := by
  simp [nodeTag,show ¬N+1+i.val<N+1 by omega,i.isLt]

theorem node_strict {N : ℕ} {t n : Fin (N+1) → ℝ} (ok : ScheduleOK t n)
    (i j : ℕ) (h : i<j) (hj : j ≤ 2*N+1) :
    nodeFn (fun k => -n k) t i < nodeFn (fun k => -n k) t j := by
  by_cases hi : i<N+1
  · by_cases hj' : j<N+1
    · simpa [nodeFn,nodeTag,hi,hj'] using neg_lt_neg (ok.rightOrder (show (⟨i,hi⟩ : Fin (N+1)) < ⟨j,hj'⟩ from h))
    · have hpos : j-(N+1)<N+1 := by omega
      simp [nodeFn,nodeTag,hi,hj',hpos]
      linarith [ok.positiveRight ⟨i,hi⟩,ok.positiveLeft ⟨j-(N+1),hpos⟩]
  · have hj' : ¬j<N+1 := by omega
    have hu : i-(N+1)<N+1 := by omega
    have hv : j-(N+1)<N+1 := by omega
    simp [nodeFn,nodeTag,hi,hj',hu,hv]
    exact ok.leftOrder (by change i-(N+1)<j-(N+1); omega)

private theorem mapped_dirichlet {α β : Type*} (s v : β → ℝ) (F : α → β) (ls : List α) :
    dirichletPath s v (ls.map F) = dirichletPath (fun i => s (F i)) (fun i => v (F i)) ls := by
  induction ls using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b xs _ ih =>
    change _+dirichletPath s v ((b::xs).map F) = _+_
    rw [ih b]

private theorem dirichlet_snoc {α : Type*} (s v : α → ℝ) (a b : α) (ls : List α) :
    dirichletPath s v ((a::ls)++[b]) = dirichletPath s v (a::ls) +
      (v b-v ((a::ls).getLast (by simp)))^2/(2*(s b-s ((a::ls).getLast (by simp)))) := by
  induction ls generalizing a with
  | nil => simp [dirichletPath]
  | cons d ls ih =>
    change _+dirichletPath s v ((d::ls)++[b]) = _+_
    rw [ih]
    simp only [dirichletPath,List.getLast_cons_cons]
    ring

private theorem range_energy (s v : ℕ → ℝ) (k : ℕ) :
    dirichletPath s v (List.range (k+1)) = prefixEnergy s v k/2 := by
  induction k with
  | zero => simp [List.range_succ,dirichletPath,prefixEnergy]
  | succ k ih =>
    have hh : List.range (k+1) ≠ [] := by simp
    rw [List.range_succ]
    generalize he : List.range (k+1) = ls at *
    cases ls with
    | nil => contradiction
    | cons a xs =>
      rw [dirichlet_snoc,ih]
      have hlast : (a::xs).getLast (by simp)=k := by simp [← he]
      rw [hlast,prefixEnergy,mul_comm (2:ℝ),div_mul_eq_div_div]
      ring

theorem nodeTags_list (N : ℕ) :
    (List.range ((2*N+1)+1)).map (nodeTag N) =
      ((List.finRange (N+1)).map Sum.inl) ++ ((List.finRange (N+1)).map Sum.inr) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    rw [List.getElem_map,List.getElem_range]
    by_cases h : i<N+1
    · rw [List.getElem_append_left (by simpa using h)]
      simp [nodeTag,h]
    · rw [List.getElem_append_right (by simpa using (le_of_not_gt h))]
      simp only [List.length_map,List.length_finRange,List.getElem_map,List.getElem_finRange]
      have h' : i-(N+1)<N+1 := by simp at hi; omega
      simp [nodeTag,h,h']

theorem D_eq_prefix {N : ℕ} (t n b c : Fin (N+1) → ℝ) :
    D t n b c = prefixEnergy (nodeFn (fun i => -n i) t) (nodeFn c b) (2*N+1)/2 := by
  rw [D,← nodeTags_list,mapped_dirichlet,← range_energy]
  rfl

end AmbidextrousSofa.Ordered
