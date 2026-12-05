import CrossingVariants.DrawingModel

namespace CrossingVariants

def single (i : Fin n) : Mask n := makeMask n fun j => decide (i=j)

theorem survives_single (n) (i : Fin n) (s : Mask n) :
    survives n (single i) s = coordinate n s i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    have empty (m) (x : Mask m) : survives m (makeMask m fun _ => false) x = true := by
      induction m with
      | zero => rfl
      | succ m ih => obtain ⟨c,x⟩ := x; simpa [makeMask,survives] using ih x
    have nz (j : Fin n) : j.succ ≠ 0 := Fin.succ_ne_zero j
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [single,coordinate,makeMask,survives,empty,Ne.symm (nz _)]
    · simpa [single,coordinate,makeMask,survives,nz] using ih j s

theorem observed_vertices (s : Mask n) : observed (singletonMasks n) s = (size n s : Q) := by
  change total ((List.finRange n).map single) _ = _
  simp only [total,List.map_map,Function.comp_def,survives_single]
  change total (List.finRange n) _ = _; rw [indic_count,← size_count]

theorem survives_inter (n) (w s : Mask n) (f : Fin n → Bool) :
    survives n w (selectEligible s f) = (survives n w s && survives n w (makeMask n f)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w; obtain ⟨b,s⟩ := s
    simp only [selectEligible,makeMask,coordinate,Fin.cases_zero,Fin.cases_succ,survives] at *
    rw [ih w s (fun i => f i.succ)]
    cases a <;> cases b <;> cases f 0 <;> simp <;> grind

theorem miss_le_hits (n) (w : Mask n) (f : Fin n → Bool) :
    1-oneIf (survives n w (makeMask n fun i => !f i)) ≤ (size n (selectEligible w f) : Q) := by
  induction n with
  | zero => change (1 : Q)-1 ≤ 0; decide +kernel
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    have H := ih w (fun i => f i.succ)
    have nn : (0 : Q) ≤ size n (selectEligible w fun i => f i.succ) := by exact_mod_cast Nat.zero_le _
    simp only [selectEligible,makeMask,coordinate,Fin.cases_zero,Fin.cases_succ,survives,size] at *
    cases a <;> cases f 0 <;> simp [oneIf] at * <;> grind

def degreeAt (P : DrawingPresentation) (ys : List Nat) (i : Fin P.dimension) :=
  incidence (ys.map P.endpoints) i

def bonus (a b : Q) (j : Nat) := max 0 (b-a*(j : Q))

def bonusSum (P : DrawingPresentation) (ys : List Nat) (s : Mask P.dimension) (a b : Q) :=
  total (List.finRange P.dimension) fun i => oneIf (coordinate _ s i)*bonus a b (degreeAt P ys i)

/-- Delete all vertices of positive pruning gain from a restricted edge set. -/
theorem prune_bound {S l} (F : DrawingSemantics S) (line : Valid S l) (ha : 0 ≤ l.a)
    {n m X} (d : S n m X) (s : Mask (F.presentation d).dimension) (ys : List Nat)
    (nd : ys.Nodup) (inside : ∀ e ∈ ys, e ∈ activeEdges (F.presentation d).endpoints s (F.presentation d).edges) :
    let P := F.presentation d
    l.a*ys.length-numberX P.crosses ys+bonusSum P ys s l.a l.b ≤ l.b*observed P.vertices s := by
  let P := F.presentation d
  let E := ys.map P.endpoints
  let V := List.finRange P.dimension
  let deg := degreeAt P ys
  let pick := fun i => coordinate _ s i && decide (0 < l.b-l.a*deg i)
  let remain := selectEligible s (fun i => !pick i)
  let rest := activeEdges P.endpoints remain ys
  have act (e) (he : e ∈ ys) : survives _ (P.endpoints e) s = true := (List.mem_filter.mp (inside e he)).2
  have sub : ∀ e ∈ rest, e ∈ activeEdges P.endpoints remain P.edges := by
    intro e he; obtain ⟨hy,hs⟩ := List.mem_filter.mp he
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp (inside e hy)).1,hs⟩
  have base := line (F.restriction d remain rest (nd.filter _) sub)
  have xc : numberX P.crosses rest ≤ numberX P.crosses ys := by
    unfold rest activeEdges numberX; rw [pairs_filter]; exact_mod_cast List.length_filter_le ..
  have pay := total_mono E (f := fun w => 1-oneIf (survives _ w remain))
    (g := fun w => (size _ (selectEligible w pick) : Q)) (by
      intro w hw; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
      dsimp only [remain]; rw [survives_inter,act e he,Bool.true_and]; exact miss_le_hits ..)
  have left : total E (fun w => 1-oneIf (survives _ w remain)) =
      (ys.length : Q)-(rest.length : Q) := by
    have h := total_linear E 1 (-1) (fun _ => 1) (fun w => oneIf (survives _ w remain))
    simp only [Rat.one_mul,Rat.neg_mul,Rat.one_mul,total_const,Rat.mul_one,← Rat.sub_eq_add_neg] at h
    change total E _ = (E.length : Q)-observed E remain at h
    rw [h]; simp only [E,List.length_map,observed_map]; rfl
  rw [left] at pay
  have charges := eligible_sum E pick
  simp only [total,List.map_map,Function.comp_def] at charges
  change total V (fun i => oneIf (pick i)*(deg i : Q)) = total E (fun w => (size _ (selectEligible w pick) : Q)) at charges
  rw [← charges] at pay
  have scaled := Rat.mul_le_mul_of_nonneg_left pay ha
  have vertices : observed P.vertices s-observed P.vertices remain = total V (fun i => oneIf (pick i)) := by
    change observed (singletonMasks _) _-observed (singletonMasks _) _ = _
    rw [observed_vertices,observed_vertices,size_count,size_count,← indic_count,← indic_count]
    have eq (i) : oneIf (coordinate _ s i) = 1*oneIf (coordinate _ remain i)+1*oneIf (pick i) := by
      simp only [remain,selectEligible,coordinate_makeMask,pick]
      cases coordinate P.dimension s i <;> cases decide (0 < l.b-l.a*deg i) <;> decide +kernel
    rw [total_congr _ (fun i _ => eq i),total_linear]; change _ = total V _; grind
  have account : bonusSum P ys s l.a l.b = l.b*total V (fun i => oneIf (pick i))+
      (-l.a)*total V (fun i => oneIf (pick i)*(deg i : Q)) := by
    rw [← total_linear]; apply total_congr; intro i _
    change oneIf (coordinate _ s i)*max 0 (l.b-l.a*deg i) = _
    by_cases h : 0 < l.b-l.a*deg i <;> cases hs : coordinate P.dimension s i <;>
      simp [pick,h,oneIf] <;> grind
  change l.a*(rest.length : Q)-l.b*observed P.vertices remain ≤ numberX P.crosses rest at base
  have dist (u v w : Q) : u*(v-w) = u*v-u*w := by grind
  dsimp only; rw [account,← vertices,dist,Rat.neg_mul]; rw [dist] at scaled; grind only

theorem bonus_decreasing {a b : Q} (ha : 0 ≤ a) : Decreasing (bonus a b) := by
  intro j; unfold bonus; grind

theorem bonus_convex (a b : Q) : Convex (bonus a b) := by
  intro j; unfold bonus; grind

/-- Average random edge priorities after pruning. -/
theorem pruning_priority {S l} (F : DrawingSemantics S) (line : Valid S l) (ha : 0 ≤ l.a)
    {n m X} (d : S n m X) (s : Mask (F.presentation d).dimension) :
    let P := F.presentation d
    let es := activeEdges P.endpoints s P.edges
    total es (fun e => priority l.a (es.countP (P.crosses e))) + bonusSum P es s l.a l.b ≤
      l.b*observed P.vertices s := by
  let P := F.presentation d
  let es := activeEdges P.endpoints s P.edges
  let bsum := bonusSum P es s l.a l.b
  have H := priority_inequality P.crosses P.loopless l.a (l.b*observed P.vertices s-bsum) es (P.distinct.filter _) (by
    intro ys perm
    let hist := fun _ : Nat => 0
    let K := keptEdges P.crosses l.a hist ys
    have sub := kept_sublist P.crosses l.a hist ys
    have bound := prune_bound F line ha d s K ((perm.nodup_iff.mpr (P.distinct.filter _)).sublist sub)
      (fun e he => perm.mem_iff.mp (sub.subset he))
    have weaker : bsum ≤ bonusSum P K s l.a l.b := by
      apply total_mono; intro i _
      have le := (sub.map P.endpoints).countP_le (p := fun w => coordinate P.dimension w i)
      have eq := (perm.map P.endpoints).countP_eq (p := fun w => coordinate P.dimension w i)
      have nd : (degreeAt P K i : Q) ≤ degreeAt P es i := by
        apply Rat.natCast_le_natCast.mpr; exact Nat.le_trans le (Nat.le_of_eq eq)
      have := Rat.mul_le_mul_of_nonneg_left nd ha
      cases h : coordinate P.dimension s i <;> simp [oneIf,bonus] <;> grind
    have ⟨hk,hx⟩ := kept_counts P.crosses P.symmetric l.a ys hist hist
    dsimp only; change _ ≤ _ at bound
    rw [hk,hx]; change l.a*(K.length : Q)-(total K (fun _ => (0 : Q))+numberX P.crosses K) ≤ _
    rw [total_const,Rat.mul_zero,Rat.zero_add]; grind)
  dsimp only; grind only
end CrossingVariants
