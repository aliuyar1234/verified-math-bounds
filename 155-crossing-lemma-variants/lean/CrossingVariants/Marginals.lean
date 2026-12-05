import CrossingVariants.Pruning

namespace CrossingVariants

def without : (n : Nat) → Mask n → Mask n → Mask n
  | 0, _, _ => ()
  | n+1, (a,w), (b,c) => (a && !b,without n w c)

theorem without_disjoint (n) (w c : Mask n) : disjoint n c (without n w c) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a,w⟩ := w; obtain ⟨b,c⟩ := c
    exact ⟨by cases a <;> cases b <;> rfl,ih w c⟩

theorem without_join (n) (w c : Mask n) (h : survives n c w = true) :
    joinMask n c (without n w c) = w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w; obtain ⟨b,c⟩ := c
    simp only [survives,Bool.and_eq_true] at h
    obtain ⟨hb,ht⟩ := h
    cases a <;> cases b <;> simp [without,joinMask,ih w c ht] at * <;> rfl


private theorem mean_singletons (ws : List (Mask n))
    (separate : ws.Pairwise (disjoint n)) (arity : ∀ w ∈ ws, size n w = 1)
    (p : Q) (g : Nat → Q) (d : Nat) :
    expect p n (fun s => g (d+ws.countP (fun w => survives n w s))) = binomial p ws.length g d := by
  induction ws generalizing d with
  | nil => simp [expect_const,binomial,independent]
  | cons w ws ih =>
    obtain ⟨dist,tail⟩ := List.pairwise_cons.mp separate
    have ar (z) (hz : z ∈ ws) := arity z (by simp [hz])
    let count := fun s => ws.countP (fun e => survives n e s)
    let diff := fun j : Nat => g (d+1+j)-g (d+j)
    let fs := ws.map fun z => (true,z)
    have cond := foreign_condition p n w fs (by
      intro e he; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he; exact dist z hz) diff
    have cc (s) : featureCount fs s = count s := by simp [fs,featureCount,count,List.countP_map,Function.comp_def]
    simp only [cc,arity w (by simp),Rat.pow_one] at cond
    have eq (s) : g (d+(w::ws).countP (fun e => survives n e s)) =
      1*g (d+count s)+1*(oneIf (survives n w s)*diff (count s)) := by
      rw [List.countP_cons]; dsimp [diff,count]; cases survives n w s <;> simp [oneIf] <;> grind
    have ex := expect_linear p 1 (-1) n (fun s => g (d+1+count s)) (fun s => g (d+count s))
    have step : expect p n (fun s => diff (count s)) =
        expect p n (fun s => g (d+1+count s))-expect p n (fun s => g (d+count s)) := by
      simpa only [diff,Rat.one_mul,Rat.neg_mul,← Rat.sub_eq_add_neg] using ex
    rw [show (fun s => g (d+(w::ws).countP (fun e => survives n e s))) = _ from funext eq,
      expect_linear,cond,step]
    simp only [count,ih tail ar,List.length_cons,binomial_succ,mix]; grind

private theorem size_zero_unique (n) (w v : Mask n) (hw : size n w = 0) (hv : size n v = 0) : w=v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w; obtain ⟨b,v⟩ := v; cases a <;> cases b <;> simp [size] at * <;> grind

private theorem zero_disjoint (n) (w v : Mask n) (hz : size n w = 0 ∨ size n v = 0) : disjoint n w v := by
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a,w⟩ := w; obtain ⟨b,v⟩ := v; cases a <;> cases b <;>
      simp [size,disjoint] at hz ⊢ <;> apply ih <;> omega

private theorem separate_singletons (n) (w v : Mask n) (hw : size n w=1) (hv : size n v=1) (ne : w≠v) :
    disjoint n w v := by
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a,w⟩ := w; obtain ⟨b,v⟩ := v
    cases a <;> cases b
    · exact ⟨rfl,ih w v (by simpa [size] using hw) (by simpa [size] using hv) (fun h => ne (by rw [h]))⟩
    · exact ⟨rfl,zero_disjoint n w v (.inr (by simpa [size] using hv))⟩
    · exact ⟨rfl,zero_disjoint n w v (.inl (by simpa [size] using hw))⟩
    · have eq := size_zero_unique n w v (by simpa [size] using hw) (by simpa [size] using hv)
      exact False.elim (ne (by rw [eq]))

/-- The conditional sampled host degree is exactly binomial, for any test
function. Distinct simple edges at a vertex have distinct opposite endpoints. -/
theorem exact_degree_marginal (P : DrawingPresentation) (i : Fin P.dimension) (p : Q) (g : Nat → Q) :
    expect p P.dimension (fun s => oneIf (coordinate _ s i)*
      g (degreeAt P (activeEdges P.endpoints s P.edges) i)) = p*binomial p (degreeAt P P.edges i) g 0 := by
  let c := single i
  let es := P.edges.filter fun e => coordinate _ (P.endpoints e) i
  let other := fun e => without P.dimension (P.endpoints e) c
  let ws := es.map other
  let fs := ws.map fun w => (true,w)
  have hc : size P.dimension c = 1 := one_mask_size _ i
  have join (e) (he : e ∈ es) : joinMask _ c (other e) = P.endpoints e := by
    apply without_join; rw [survives_single]; exact (List.mem_filter.mp he).2
  have ar (e) (he : e ∈ es) : size P.dimension (other e) = 1 := by
    have H := size_disjoint_join _ c (other e) (without_disjoint ..)
    rw [join e he,P.two e (List.mem_filter.mp he).1,hc] at H; omega
  have pw : ws.Pairwise (disjoint P.dimension) := by
    apply List.pairwise_map.mpr
    have distinct : es.Nodup := P.distinct.filter _
    apply distinct.imp_of_mem
    intro e f he hf ne
    apply separate_singletons _ _ _ (ar e he) (ar f hf)
    intro eq
    exact ne (P.simple e (List.mem_filter.mp he).1 f (List.mem_filter.mp hf).1 (by rw [← join e he,← join f hf,eq]))
  have cond := foreign_condition p P.dimension c fs (by
    intro z hz; obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hw; exact without_disjoint ..) g
  have cc (s) : featureCount fs s = ws.countP (fun w => survives _ w s) := by
    simp [fs,featureCount,List.countP_map,Function.comp_def]
  have len : ws.length = degreeAt P P.edges i := by
    simp only [ws,es,List.length_map,degreeAt,incidence,List.countP_map,Function.comp_def,← List.countP_eq_length_filter]
  have law := mean_singletons ws pw (by intro w hw; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw; exact ar e he) p g 0
  simp only [Nat.zero_add,len] at law
  simp only [cc,hc,Rat.pow_one,law] at cond
  rw [← cond]; congr 1; funext s; rw [survives_single]
  cases hs : coordinate P.dimension s i
  · simp [oneIf]
  · have hsc : survives _ c s = true := (survives_single _ _ _).trans hs
    have count (e) (he : e ∈ es) : survives _ (P.endpoints e) s = survives _ (other e) s := by
      have h := survives_join _ c (other e) s; simpa [join e he,hsc] using h
    have cmp := List.countP_congr (p := fun e => survives _ (P.endpoints e) s)
      (q := fun e => survives _ (other e) s) (l := es) (fun e he => by rw [count e he])
    simp only [ws,List.countP_map,Function.comp_def,← cmp]
    congr 2
    simp [degreeAt,incidence,activeEdges,es,List.countP_map,List.countP_filter,Function.comp_def,Bool.and_comm]


theorem vertex_bonus_marginal (P : DrawingPresentation) (i : Fin P.dimension) {a b p : Q}
    (_hl : 0 ≤ p) (_hu : p ≤ 1) :
    p*binomial p (degreeAt P P.edges i) (bonus a b) 0 ≤
      expect p P.dimension (fun s => oneIf (coordinate _ s i)*
        bonus a b (degreeAt P (activeEdges P.endpoints s P.edges) i)) := by
  rw [exact_degree_marginal]; exact Rat.le_refl

theorem partner_marginal (C : OrderingChart n) {p a : Q}
    (hl : 0 < p) (hu : p ≤ 1) (e) (he : e ∈ C.edges) :
      p^2*binomial (p^2) (C.partners e).length (priority a) 0 ≤
      expect p n (fun s => oneIf (survives n (C.endpoints e) s)*priority a ((C.sample s).countP (C.conflict e))) := by
    let ws := (C.partners e).map C.endpoints
    let features := ws.map fun w => (true,w)
    have dis (z) (hz : z ∈ features) : disjoint n (C.endpoints e) z.2 := by
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hw
      obtain ⟨f₁,f₂⟩ := List.mem_filter.mp hf; exact C.foreign e he f f₁ f₂
    have size' (w) (hw : w ∈ ws) : size n w = 2 := by
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hw; exact C.edgeSize f (List.mem_filter.mp hf).1
    have cond := foreign_condition p n (C.endpoints e) features dis (priority a)
    have comp := convex_partner_comparison (Rat.le_of_lt hl) hu ws size' (priority_convex a)
    have cc (s) : featureCount features s = ws.countP (fun w => survives n w s) := by
      simp [features,featureCount,List.countP_map,Function.comp_def]
    simp only [cc,C.edgeSize e he] at cond
    dsimp only [ws] at cond comp
    simp only [List.length_map] at comp
    simp only [degree_sample]
    rw [cond]; exact Rat.mul_le_mul_of_nonneg_left comp (Rat.pow_nonneg (Rat.le_of_lt hl))
end CrossingVariants
