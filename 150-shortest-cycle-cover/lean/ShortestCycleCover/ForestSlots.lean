import ShortestCycleCover.ForestReserves

namespace ShortestCycleCover.Graph

def closedGroup (Q : Graph) (R : Q.Mask) (V : Q.Vertex → Bool) := ∀ e, R e=true → Q.cut V e=false

theorem forest_covered {Q : Graph} (R : Q.Mask) (forest : Q.Forest R) (V : Q.Vertex → Bool)
    (ends : ∀ e, R e=true → V (Q.tail e)=true ∧ V (Q.head e)=true) :
    Q.size R≤(Q.vertices.filter V).length := by
  by_cases some : ∃ v, V v=true
  · exact Nat.le_of_lt (forest_size Q _ forest _ some ends)
  · have zero : ∀ e, R e=false := by
      intro e; cases h : R e with
      | false => rfl
      | true => exact False.elim (some ⟨_,(ends _ h).1⟩)
    have nil : Q.size R=0 := by unfold size; rw [List.filter_eq_nil_iff.mpr (by simp [zero])]; rfl
    omega

/-- A disjoint nonempty closed vertex group reserves a component of a forest.
    Groups may be singletons or larger blocks. -/
theorem forest_slots {Q : Graph} (R : Q.Mask) (forest : Q.Forest R) (V : Q.Vertex → Bool)
    (ends : ∀ e, R e=true → V (Q.tail e)=true ∧ V (Q.head e)=true)
    (slots : List (Q.Vertex → Bool))
    (valid : ∀ g ∈ slots, (∃ v,g v=true) ∧ (∀ v,g v=true → V v=true) ∧ Q.closedGroup R g)
    (disjoint : slots.Pairwise (fun a b => ∀ v,a v=true → b v=false)) :
    Q.size R+slots.length≤(Q.vertices.filter V).length := by
  induction slots generalizing R V with
  | nil => simpa using forest_covered R forest V ends
  | cons g slots ih =>
    obtain ⟨active,inside,closed⟩ := valid g (by simp)
    obtain ⟨apart,tail⟩ := List.pairwise_cons.mp disjoint
    let A := fun e => R e && g (Q.tail e)
    let B := fun e => R e && !g (Q.tail e)
    let W := fun v => V v && !g v
    have equal (e : Q.Edge) (he : R e=true) : g (Q.tail e)=g (Q.head e) := by
      have := closed e he; change (g (Q.tail e) ^^ g (Q.head e))=false at this
      cases a : g (Q.tail e) <;> cases b : g (Q.head e) <;> simp_all
    have remain (e : Q.Edge) (he : B e=true) : R e=true := ((Bool.and_eq_true _ _).mp he).1
    have sizeA := forest_size Q A (fun f sub => forest f (fun e he => ((Bool.and_eq_true _ _).mp (sub e he)).1)) g active (by
      intro e he; obtain ⟨hit,on⟩ := (Bool.and_eq_true _ _).mp he
      exact ⟨on,(equal e hit).symm.trans on⟩)
    have rest := ih B (fun f sub => forest f (fun e he => remain e (sub e he))) W (by
      intro e he; obtain ⟨hit,off⟩ := (Bool.and_eq_true _ _).mp he
      obtain ⟨l,r⟩ := ends e hit
      exact ⟨(Bool.and_eq_true _ _).mpr ⟨l,off⟩,(Bool.and_eq_true _ _).mpr ⟨r,equal e hit ▸ off⟩⟩)
      (by intro s hs
          obtain ⟨p,v,h⟩ := valid s (by simp [hs])
          refine ⟨p,?_,fun e he => h e (remain e he)⟩
          intro w hw; have no : g w=false := by cases z : g w <;> simp_all
          simp [W,v w hw,no]) tail
    have sizeE : Q.size A+Q.size B=Q.size R := by
      unfold size; simp only [← nsum_bool,← nsum_add]; apply nsum_congr; intro e _
      unfold A B; cases R e <;> cases g (Q.tail e) <;> rfl
    have sizeV : (Q.vertices.filter g).length+(Q.vertices.filter W).length=(Q.vertices.filter V).length := by
      simp only [← nsum_bool,← nsum_add]; apply nsum_congr; intro w _
      have h := inside w; cases a : g w <;> cases b : V w <;> simp_all [W]
    rw [List.length_cons]; omega

end ShortestCycleCover.Graph
