import ShortestCycleCover.IsolatedPentagons

namespace ShortestCycleCover.Graph

/-- Component reserves used in the two global discharging rules of Lemma 17. -/
structure ForestAccount (Q : Graph) (active : Q.Vertex → Bool) where
  edges : Q.Mask
  forest : Q.Forest edges
  slots : Nat
  tag : Q.Vertex → Option (Fin slots)
  inhabitedSlot : ∀ i, ∃ v, active v=true ∧ tag v=some i
  closed : ∀ e, edges e=true → active (Q.tail e)=true ∧ active (Q.head e)=true ∧ tag (Q.tail e)=tag (Q.head e)

theorem ForestAccount.extra {Q : Graph} {active : Q.Vertex → Bool} (f : ForestAccount Q active)
    (free : ∃ v, active v=true ∧ f.tag v=none) :
    Q.size f.edges+f.slots+1 ≤ (Q.vertices.filter active).length := by
  let slot := fun v : Q.Vertex => (f.tag v).elim (Fin.last f.slots) Fin.castSucc
  have filled (i : Fin (f.slots+1)) : ∃ v, active v=true ∧ slot v=i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · obtain ⟨v,hv,ht⟩ := free; exact ⟨v,hv,by simp [slot,ht]⟩
    · obtain ⟨v,hv,ht⟩ := f.inhabitedSlot j; exact ⟨v,hv,by simp [slot,ht]⟩
  have bound := forest_partition Q _ f.forest active _ slot filled (by
    intro e he; obtain ⟨a,b,c⟩ := f.closed e he; exact ⟨a,b,by simp [slot,c]⟩)
  omega

theorem ForestAccount.base {Q : Graph} {active : Q.Vertex → Bool} (f : ForestAccount Q active) :
    Q.size f.edges+f.slots ≤ (Q.vertices.filter active).length := by
  by_cases avail : ∃ v, active v=true ∧ f.tag v=none
  · have := f.extra avail; omega
  by_cases pos : 0<f.slots
  · let slot := fun v => (f.tag v).getD ⟨0,pos⟩
    apply forest_partition Q _ f.forest active _ slot
    · intro i; obtain ⟨v,hv,ht⟩ := f.inhabitedSlot i; exact ⟨v,hv,by simp [slot,ht]⟩
    · intro e he; obtain ⟨a,b,c⟩ := f.closed e he; exact ⟨a,b,by simp [slot,c]⟩
  · have noEdge (e : Q.Edge) : f.edges e=false := by
      cases he : f.edges e with
      | false => rfl
      | true =>
        have a := (f.closed e he).1
        cases h : f.tag (Q.tail e) with
        | none => exact False.elim (avail ⟨_,a,h⟩)
        | some i => have := i.isLt; omega
    have hz : Q.size f.edges=0 := by unfold size; rw [List.filter_eq_nil_iff.mpr (by simp [noEdge])]; rfl
    omega

/-- A published reserve is an isolated short factor circuit or part of a paired
    block of intersecting pentagons. Its circuit is therefore outside type N. -/
def ReserveType (G : Graph) (C : G.Mask) := G.size C ∈ [2,4,6] ∨
  ∃ P : G.Mask, G.Pentagon P ∧ C≠P ∧ ∃ e, C e=true ∧ P e=true

theorem isolated_ineligible {G : Graph} {P : G.Mask} (h : G.IsolatedPentagon P) : ¬G.ReserveType P := by
  intro reserve; rcases reserve with short|⟨D,p,ne,e,a,b⟩
  · have five := h.1.2; simp [five] at short
  · have := h.2 D p ne e a; simp_all

structure DischargeSample (G : Graph) (selected : List G.Mask) where
  quotient : Graph
  active : quotient.Vertex → Bool
  component : quotient.Vertex → G.Mask
  represented : ∀ P ∈ selected, ∃ v, active v=true ∧ component v=P
  red : ForestAccount quotient active
  green : ForestAccount quotient active
  reserveRed : ∀ v i, red.tag v=some i → G.ReserveType (component v)
  reserveGreen : ∀ v i, green.tag v=some i → G.ReserveType (component v)
  cover : G.Cover
  localCharge : Rat
  edgeCharge : (cover.length:Rat) ≤ localCharge+2*(quotient.size red.edges:Rat)+(quotient.size green.edges:Rat)

def DischargeSample.table {G : Graph} {ps : List G.Mask} (a : DischargeSample G ps) :=
  let v : Rat := (a.quotient.vertices.filter a.active).length
  a.localCharge+2*(v-a.red.slots)+(v-a.green.slots)

/-- This is a more detailed external interface than the printed minimum in
    Lemma 19. It exposes the original forest counts/reserves used in the
    proof of Lemma 17 and the original Figure 3 mixture. No additive
    improvement, modified quotient, or projected-cover estimate is supplied. -/
structure Lukotka17Accounts where
  accounts : ∀ (G : Graph) (F : G.Mask), G.Cubic → G.Bridgeless →
    (∀ v, G.degree F v=2) → G.OddFiveAfter F →
    ∀ ps : List G.Mask, ps.Nodup → (∀ P, P ∈ ps ↔ G.IsFactorPentagon F P) →
    ∃ (A : G.Cover) (d : Distribution (DischargeSample G ps)),
      (A.length:Rat)/3+(2/3)*d.mean DischargeSample.table ≤ 14*(G.m:Rat)/9+(2/3)*(ps.length:Rat)

theorem discharge_event {G : Graph} {ps : List G.Mask} (s : DischargeSample G ps)
    (isolated : ∀ P ∈ ps, G.IsolatedPentagon P) :
    (s.cover.length:Rat) ≤ s.table-3*indicator (decide (0<ps.length)) := by
  let n := (s.quotient.vertices.filter s.active).length
  have cost := s.edgeCharge
  have reserve (f : ForestAccount s.quotient s.active)
      (kinds : ∀ v i, f.tag v=some i → G.ReserveType (s.component v)) :
      (s.quotient.size f.edges:Rat)+(f.slots:Rat)+indicator (decide (0<ps.length)) ≤ (n:Rat) := by
    by_cases nonempty : 0<ps.length
    · have some : ∃ P, P ∈ ps := by
        cases ps with
        | nil => simp at nonempty
        | cons a xs => exact ⟨a,by simp⟩
      obtain ⟨P,m⟩ := some
      obtain ⟨v,active,eq⟩ := s.represented P m
      have untagged : f.tag v=none := by
        cases hv : f.tag v with
        | none => rfl
        | some i => have typ := kinds v i hv; rw [eq] at typ; exact False.elim (isolated_ineligible (isolated P m) typ)
      have b : (s.quotient.size f.edges:Rat)+(f.slots:Rat)+1 ≤ (n:Rat) := by exact_mod_cast f.extra ⟨v,active,untagged⟩
      simpa [nonempty,indicator] using b
    · have b : (s.quotient.size f.edges:Rat)+(f.slots:Rat) ≤ (n:Rat) := by exact_mod_cast f.base
      simp only [nonempty,decide_false]; rw [show indicator false=0 from rfl]; grind
  have red := reserve _ s.reserveRed; have green := reserve _ s.reserveGreen
  unfold DischargeSample.table; dsimp [n] at red green; grind

theorem cubic_additive_from_accounts (ed : Edmonds) (lk : Lukotka17Accounts) (G : Graph)
    (c : G.Cubic) (br : G.Bridgeless) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ max (14*(G.m:Rat)/9) (212*(G.m:Rat)/135-1/3) := by
  obtain ⟨ps,nd,all⟩ := G.isolated_family
  obtain ⟨D,support,hy⟩ := uniform_factors ed G c br
  let selected := fun M : G.Mask => ps.filter (fun P => selects P M)
  have complete (M : G.Mask) (P : G.Mask) : P ∈ selected M ↔ G.IsFactorPentagon (complement M) P := by
    simp only [selected,List.mem_filter,all,selects_iff,IsFactorPentagon,complement,Bool.not_eq_true']
  have get (M : G.Mask) (hm : M ∈ D.outcomes) :=
    lk.accounts G (complement M) c br (fun v => by
      have h := complement_degree M v; have := (support M hm).1 v; have := c v; omega) (support M hm).2
      (selected M) (List.filter_sublist.nodup nd) (complete M)
  obtain ⟨M,hm⟩ := D.nonempty
  obtain ⟨A,_,_⟩ := get M hm
  obtain ⟨C,shortest⟩ := shortest_exists A
  let n := fun M : G.Mask => (selected M).length
  have each (M : G.Mask) (hm : M ∈ D.outcomes) :
      (C.length:Rat) ≤ 14*(G.m:Rat)/9+(2/3)*(n M:Rat)+(-2)*indicator (decide (0<n M)) := by
    obtain ⟨A,d,mix⟩ := get M hm
    have first : (C.length:Rat) ≤ (A.length:Rat) := by exact_mod_cast shortest A
    have second (a : DischargeSample G (selected M)) (_ : a ∈ d.outcomes) :
        (C.length:Rat) ≤ a.table+((-3)*indicator (decide (0<n M))) := by
      have h := discharge_event a (fun P hp => ((complete M P).mp hp).1)
      have l : (C.length:Rat) ≤ (a.cover.length:Rat) := by exact_mod_cast shortest a.cover
      change _ ≤ _-3*indicator (decide (0<n M)) at h; grind
    have avg := d.mono second
    simp only [Distribution.const,Distribution.add] at avg
    change _ ≤ 14*(G.m:Rat)/9+(2/3)*(n M:Rat) at mix; grind
  have bound := D.mono each
  simp only [Distribution.const,Distribution.add,Distribution.scale] at bound
  let μ := D.mean (fun M => (n M:Rat))
  let q := D.mean (fun M => indicator (decide (0<n M)))
  have cap : μ ≤ (ps.length:Rat)/6 := by
    have single := total_mono (xs:=ps) (fun P hp => uniform_selection c br ((all P).mp hp).1 D support hy)
    rw [total_const] at single
    have eq (M : G.Mask) : (n M:Rat)=total ps (fun P => indicator (selects P M)) := (total_indicator ..).symm
    dsimp [μ]; simp only [eq,Distribution.sum]; grind
  have qpos : 0 ≤ q := by
    have h := D.mono (f:=fun _ => 0) (g:=fun M => indicator (decide (0<n M))) (by
      intro M _; cases decide (0<n M) <;> simp [indicator] <;> grind)
    simpa [q] using h
  have active : μ ≤ (ps.length:Rat)*q := by
    rw [← Distribution.scale]
    apply D.mono; intro M _
    by_cases h : 0<n M
    · have r : (n M:Rat) ≤ (ps.length:Rat) := by exact_mod_cast List.length_filter_le (fun P => selects P M) ps
      simpa [h,indicator] using r
    · have z : n M=0 := by omega
      simp [z,indicator]
  have pack : 5*(ps.length:Rat) ≤ (G.n:Rat) := by exact_mod_cast pentagon_packing c ps nd (fun P hp => (all P).mp hp)
  have ord : 3*(G.n:Rat)=2*(G.m:Rat) := by exact_mod_cast cubic_order c
  refine ⟨C,shortest,Cubic.connected_additive _ _ μ q (ps.length:Rat) qpos (by grind) cap active ?_⟩
  dsimp [μ,q]; grind

end ShortestCycleCover.Graph
