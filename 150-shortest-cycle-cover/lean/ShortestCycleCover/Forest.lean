import ShortestCycleCover.FlowLift

namespace ShortestCycleCover
namespace Graph

def Submask {G : Graph} (a b : G.Mask) := ∀ e, a e=true → b e=true
def Forest (G : Graph) (F : G.Mask) := ∀ f, Submask f F → G.Even f → ∀ e, f e=false

def mergeVertex {n : Nat} (u w v : Fin n) : Fin n := if v=u then w else v

@[reducible] def merge (G : Graph) (u w : G.Vertex) : Graph :=
  ⟨G.n,G.m,fun e => mergeVertex u w (G.tail e),fun e => mergeVertex u w (G.head e)⟩

theorem merge_lift (G : Graph) (e : G.Edge) (f : G.Mask) (hf : (G.merge (G.tail e) (G.head e)).Even f) :
    ∃ g : G.Mask, G.Even g ∧ ∀ i, i≠e → g i=f i := by
  obtain ⟨g,eg,ext⟩ := G.binary_lift (fun i => decide (i=e)) f (by
    intro S closed
    have zero := closed e (by simp)
    have agree : S (G.tail e)=S (G.head e) := by
      unfold cut at zero; cases a : S (G.tail e) <;> cases b : S (G.head e) <;> simp_all
    have preserve (v : G.Vertex) : S (mergeVertex (G.tail e) (G.head e) v) = S v := by
      by_cases h : v=G.tail e <;> simp [h,mergeVertex,agree]
    have projected := (G.merge (G.tail e) (G.head e)).even_balanced f hf S
    simpa [crossing,cut,merge,preserve,size,edges] using projected)
  exact ⟨g,eg,fun i hi => ext i (by simp [hi])⟩

theorem forest_nonloop {G : Graph} {F : G.Mask} (forest : G.Forest F) (e : G.Edge) (he : F e=true) :
    G.tail e ≠ G.head e := by
  intro loopEdge
  have one : G.Even (fun i => decide (e=i)) := by
    intro v
    change G.boundary _ _=false
    rw [G.boundary_single]; simp [endParity,cut,loopEdge]
  have h := forest _ (fun i hi => by simp_all) one e
  simp at h

def eraseBit {n : Nat} (f : Fin n → Bool) (a : Fin n) := fun i => f i && decide (i≠a)

theorem erase_count {n : Nat} (f : Fin n → Bool) (a : Fin n) (ha : f a=true) :
    ((List.finRange n).filter f).length =
      ((List.finRange n).filter (eraseBit f a)).length+1 := by
  simp only [← nsum_bool]
  have split (i : Fin n) : (f i).toNat=(eraseBit f a i).toNat+(if a=i then 1 else 0) := by
    by_cases h : a=i
    · subst i; simp [ha,eraseBit]
    · simp [eraseBit,Ne.symm h,h]
  simp only [split,nsum_add,nsum_pick _ (List.nodup_finRange _) a,List.mem_finRange,↓reduceIte]

theorem forest_size (G : Graph) (F : G.Mask) (forest : G.Forest F) (active : G.Vertex → Bool)
    (nonempty : ∃ v, active v=true)
    (endpoints : ∀ e, F e=true → active (G.tail e)=true ∧ active (G.head e)=true) :
    G.size F < (G.vertices.filter active).length := by
  classical
  by_cases some : ∃ e, F e=true
  · obtain ⟨e,he⟩ := some
    let H := G.merge (G.tail e) (G.head e)
    let rest := eraseBit F e
    let free := eraseBit active (G.tail e)
    have ne := forest_nonloop forest e he
    have forest' : H.Forest rest := by
      intro f subset ef
      obtain ⟨g,eg,ag⟩ := G.merge_lift e f ef
      have sub : Submask g F := by
        intro j hj
        by_cases same : j=e
        · simpa [same] using he
        · rw [ag _ same] at hj
          have both := subset j hj
          simp only [rest,eraseBit,Bool.and_eq_true] at both
          exact both.1
      intro j
      have z := forest g sub eg j
      by_cases same : j=e
      · subst j; have x := subset e; simp [rest,eraseBit] at x; exact x
      · simpa [ag _ same] using z
    have ep := endpoints e he
    have alive : free (G.head e)=true := by simp [free,eraseBit,ep.2,Ne.symm ne]
    have ends (i : H.Edge) (hi : rest i=true) : free (H.tail i)=true ∧ free (H.head i)=true := by
      have both := hi
      simp only [rest,eraseBit,Bool.and_eq_true] at both
      have orig := endpoints i both.1
      have move (v : G.Vertex) (hv : active v=true) : free (mergeVertex (G.tail e) (G.head e) v)=true := by
        by_cases h : v=G.tail e <;> simp [free,eraseBit,mergeVertex,h,hv,ep.2,Ne.symm ne]
      exact ⟨move _ orig.1,move _ orig.2⟩
    have fewer : G.size F=H.size rest+1 := erase_count F e he
    have sub := forest_size H rest forest' free ⟨_,alive⟩ ends
    have card := erase_count active (G.tail e) ep.1
    change (G.vertices.filter active).length=(H.vertices.filter free).length+1 at card
    omega
  · have zero : G.size F=0 := by
      unfold size; rw [List.filter_eq_nil_iff.mpr (fun x _ hx => some ⟨x,hx⟩)]; rfl
    obtain ⟨v,hv⟩ := nonempty
    have mem : v ∈ G.vertices.filter active := List.mem_filter.mpr ⟨List.mem_finRange _,hv⟩
    rw [zero]; exact List.length_pos_of_mem mem
termination_by G.size F
decreasing_by exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) fewer.symm

end Graph
end ShortestCycleCover
