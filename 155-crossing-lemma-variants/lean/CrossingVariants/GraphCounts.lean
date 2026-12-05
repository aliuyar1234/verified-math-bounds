import CrossingVariants.Incidences
import CrossingVariants.RandomOrdering

namespace CrossingVariants

def crossPairs (R : Nat → Nat → Bool) : List Nat → List (Nat × Nat)
  | [] => []
  | e::es => ((es.filter (R e)).map fun f => (e,f)) ++ crossPairs R es

def numberX (R : Nat → Nat → Bool) (xs : List Nat) : Q := (crossPairs R xs).length

theorem numberX_cons (R : Nat → Nat → Bool) (e) (es : List Nat) :
    numberX R (e::es) = (es.countP (R e) : Q)+numberX R es := by
  simp [numberX,crossPairs,← List.countP_eq_length_filter]

theorem numberX_perm {xs ys} (p : xs.Perm ys) {R : Nat → Nat → Bool} (sym : ∀ i j, R i j = R j i) :
    numberX R xs = numberX R ys := by
  induction p with
  | nil => rfl
  | cons a hp ih => rw [numberX_cons,numberX_cons,ih,hp.countP_eq]
  | swap a b l =>
    simp only [numberX_cons,List.countP_cons]; rw [sym a b]; cases R b a <;> simp <;> grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem pair_mem {R xs c} (h : c ∈ crossPairs R xs) : c.1 ∈ xs ∧ c.2 ∈ xs ∧ R c.1 c.2 = true := by
  induction xs with
  | nil => simp [crossPairs] at h
  | cons e es ih =>
    simp only [crossPairs,List.mem_append,List.mem_map] at h
    rcases h with ⟨f,hf,rfl⟩|rest
    · obtain ⟨m,r⟩ := List.mem_filter.mp hf; simp [m,r]
    · have := ih rest; grind

theorem size_disjoint_join (n) (x y : Mask n) (h : disjoint n x y) :
    size n (joinMask n x y) = size n x+size n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,x⟩ := x; obtain ⟨b,y⟩ := y
    obtain ⟨hh,ht⟩ := h
    have := ih x y ht
    cases a <;> cases b <;> simp [size,joinMask] at * <;> omega

def pointSupport (ends : Nat → Mask n) (c : Nat × Nat) := joinMask n (ends c.1) (ends c.2)
def activeEdges (ends : Nat → Mask n) (s : Mask n) (xs : List Nat) := xs.filter fun e => survives n (ends e) s

theorem pairs_filter (R : Nat → Nat → Bool) (xs : List Nat) (keep : Nat → Bool) :
    crossPairs R (xs.filter keep) = (crossPairs R xs).filter (fun c => keep c.1 && keep c.2) := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    cases he : keep e <;> simp [crossPairs,he,ih,List.filter_append,List.filter_map,List.filter_filter,
      Function.comp_def,Bool.and_comm]

theorem observed_map (xs : List Nat) (ends : Nat → Mask n) (s) :
    observed (xs.map ends) s = ((activeEdges ends s xs).length : Q) := by
  unfold observed total activeEdges
  simp only [List.map_map,Function.comp_def,← List.countP_eq_length_filter]
  exact indic_count xs (fun x => survives n (ends x) s)

theorem observed_points (xs : List Nat) (R : Nat → Nat → Bool) (ends : Nat → Mask n) (s) :
    observed ((crossPairs R xs).map (pointSupport ends)) s = numberX R (activeEdges ends s xs) := by
  unfold observed total activeEdges numberX
  rw [pairs_filter]; simp only [List.map_map,Function.comp_def,pointSupport,survives_join,← List.countP_eq_length_filter]
  exact indic_count _ _

theorem degree_handshake (R : Nat → Nat → Bool) (loopless : ∀ i, R i i = false)
    (sym : ∀ i j, R i j = R j i) (xs : List Nat) :
    total xs (fun e => ((xs.filter (R e)).length : Q)) = 2*numberX R xs := by
  simp only [← List.countP_eq_length_filter]
  induction xs with
  | nil => change 0 = 2*(0 : Q); grind
  | cons e es ih =>
    rw [numberX_cons,total_cons]
    have delta (x) : (((e::es).countP (R x)) : Q) = 1*(es.countP (R x) : Q)+1*oneIf (R e x) := by
      rw [List.countP_cons,sym x e]; cases R e x <;> simp [oneIf] <;> grind
    rw [total_congr es (fun x _ => delta x),total_linear,indic_count,ih,List.countP_cons,loopless]; simp; grind

def keptEdges (R : Nat → Nat → Bool) (a : Q) (h : Nat → Nat) : List Nat → List Nat
  | [] => []
  | e::es =>
    let tail := keptEdges R a (fun x => h x+(R x e).toNat) es
    if kept a (h e) then e::tail else tail

theorem kept_sublist (R a h) (xs : List Nat) : (keptEdges R a h xs).Sublist xs := by
  induction xs generalizing h with
  | nil => exact .slnil
  | cons e es ih => rw [keptEdges]; split <;> first | exact .cons_cons _ (ih _) | exact .cons _ (ih _)

theorem kept_counts (R : Nat → Nat → Bool) (sym : ∀ i j, R i j = R j i) (a : Q)
    (xs : List Nat) (h t : Nat → Nat) :
    let ls := keptEdges R a h xs
    let v := ordersCore R a h t xs
    v.1 = (ls.length : Q) ∧ v.2.1 = total ls (fun e => (t e : Q))+numberX R ls := by
  induction xs generalizing h t with
  | nil => simp [ordersCore,keptEdges,numberX,crossPairs]; grind
  | cons e xs ih =>
    let hist := fun x => h x+(R x e).toNat
    let k := kept a (h e)
    let pay := fun x => t x+(k && R x e).toNat
    let tail := keptEdges R a hist xs
    obtain ⟨ht,hc⟩ := ih hist pay
    change (ordersCore R a hist pay xs).1 = (tail.length : Q) at ht
    change (ordersCore R a hist pay xs).2.1 = total tail (fun i => (pay i : Q))+numberX R tail at hc
    change oneIf k+(ordersCore R a hist pay xs).1 = ((if k then e::tail else tail).length : Q) ∧
      (if k then (t e : Q) else 0)+(ordersCore R a hist pay xs).2.1 =
      total (if k then e::tail else tail) (fun i => (t i : Q))+numberX R (if k then e::tail else tail)
    rw [ht,hc]
    by_cases hk : k = true
    · have sum (x) : (pay x : Q) = 1*(t x : Q)+1*oneIf (R e x) := by
        dsimp only [pay]; rw [hk,sym x e]; cases R e x <;> simp [oneIf] <;> grind
      rw [total_congr tail (fun x _ => sum x),total_linear,indic_count]
      simp only [hk,ite_true,oneIf,total_cons,numberX_cons,List.length_cons]; grind
    · have sum (x) : (pay x : Q) = (t x : Q) := by simp [pay,Bool.eq_false_iff.mpr hk]
      rw [total_congr tail (fun x _ => sum x)]
      simp [oneIf,hk,Rat.zero_add]

def keepEligible (pick : Fin n → Bool) (s : Mask n) :=
  makeMask n fun i => !pick i || coordinate n s i

theorem survive_eligible (n) (w s : Mask n) (pick : Fin n → Bool) :
    survives n (selectEligible w pick) s = survives n w (keepEligible pick s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w; obtain ⟨b,s⟩ := s
    have tail := ih w s (fun i => pick i.succ)
    simp only [selectEligible,keepEligible] at tail ⊢
    simp only [makeMask,coordinate,Fin.cases_zero,Fin.cases_succ,survives]
    rw [tail]; cases a <;> cases b <;> cases pick 0 <;> rfl

theorem observed_eligible (xs : List (Mask n)) (pick : Fin n → Bool) (s : Mask n) :
    observed (xs.map fun w => selectEligible w pick) s = observed xs (keepEligible pick s) := by
  simp [observed,total,List.map_map,Function.comp_def,survive_eligible]

end CrossingVariants
