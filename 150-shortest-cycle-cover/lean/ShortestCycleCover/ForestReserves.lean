import ShortestCycleCover.Palette
import ShortestCycleCover.TiltCover

namespace ShortestCycleCover.Graph

/-- Each disjoint nonempty closed block reserves one forest component. The
    final block can contain an isolated selected pentagon outside all reserves. -/
theorem forest_partition (G : Graph) (F : G.Mask) (hf : G.Forest F)
    (active : G.Vertex → Bool) (k : Nat) (group : G.Vertex → Fin k)
    (nonempty : ∀ i, ∃ v, active v=true ∧ group v=i)
    (ends : ∀ e, F e=true → active (G.tail e)=true ∧ active (G.head e)=true ∧ group (G.tail e)=group (G.head e)) :
    G.size F+k ≤ (G.vertices.filter active).length := by
  let E := fun i e => F e && decide (i=group (G.tail e))
  let V := fun i v => active v && decide (i=group v)
  have each (i : Fin k) : G.size (E i)+1 ≤ (G.vertices.filter (V i)).length := by
    obtain ⟨v,hv,hi⟩ := nonempty i
    have fi : G.Forest (E i) := by
      intro f sub even; apply hf f _ even
      intro e he; exact ((Bool.and_eq_true _ _).mp (sub e he)).1
    apply forest_size G _ fi
    · exact ⟨v,by simp [V,hv,hi]⟩
    · intro e he
      obtain ⟨ef,gi⟩ := (Bool.and_eq_true _ _).mp he
      have hh := ends e ef
      have eq := of_decide_eq_true gi
      simp [V,hh,eq]
  have partition {α : Type} (xs : List α) (take : α → Bool) (slot : α → Fin k) :
      nsum (List.finRange k) (fun i => (xs.filter (fun x => take x && decide (i=slot x))).length) =
      (xs.filter take).length := by
    simp only [← nsum_bool]
    rw [nsum_swap]
    apply nsum_congr; intro x _
    have eq (i : Fin k) : (take x && decide (i=slot x)).toNat = if slot x=i then (take x).toNat else 0 := by
      by_cases h : i=slot x <;> simp [h,eq_comm]
    simp only [eq,nsum_pick _ (List.nodup_finRange _) (slot x),List.mem_finRange,↓reduceIte]
  have total := nsum_mono (xs:=List.finRange k) (fun i _ => each i)
  rw [nsum_add,nsum_const,List.length_finRange,Nat.one_mul] at total
  have ep : nsum (List.finRange k) (fun i => G.size (E i))=G.size F := partition G.edges F _
  have vp : nsum (List.finRange k) (fun i => (G.vertices.filter (V i)).length)=(G.vertices.filter active).length := partition G.vertices active _
  rwa [ep,vp] at total

theorem six_changed (r g : Nat) (redEven : r%2=0) (greenEven : g%2=0)
    (changed : r<2 ∨ g<2) : r=0 ∨ g=0 := by omega

theorem six_unchanged (short long : Nat) (complements : short+long=6) (smaller : short ≤ long)
    (even : short%2=0) : short ≤ 2 := by omega

/-- A missing color reserves weight two or one in the two forests when it
    is permuted to red or green. Its mean reserve is exactly one. -/
theorem palette_reserve (x y : Bool) (h : (x || y)=true) :
    nsum (List.finRange 6) (fun i =>
      2*(decide (shuffle i (x,y)=redColor)).toNat+(decide (shuffle i (x,y)=greenColor)).toNat)=6 := by
  have all : ∀ x y : Bool, (x || y)=true →
      nsum (List.finRange 6) (fun i => 2*(decide (shuffle i (x,y)=redColor)).toNat+
        (decide (shuffle i (x,y)=greenColor)).toNat)=6 := by decide
  exact all x y h

/-- The extra three units in the second row are present on outcomes with
    a selected isolated pentagon. This theorem takes the two charge bounds
    per outcome and derives the probability and LP estimates. -/
theorem connected_from_reserve (G : Graph) (D : Distribution α) (n : α → Nat) (p : Nat)
    (C : G.Cover) (A B : α → Rat)
    (counts : ∀ x ∈ D.outcomes, n x ≤ p)
    (packing : (p:Rat) ≤ 2*(G.m:Rat)/15)
    (mean : D.mean (fun x => (n x:Rat)) ≤ (p:Rat)/6)
    (figure : ∀ x ∈ D.outcomes, (A x+2*B x)/3 ≤ 14*(G.m:Rat)/9+(2/3)*(n x:Rat))
    (first : ∀ x ∈ D.outcomes, (C.length:Rat) ≤ A x)
    (second : ∀ x ∈ D.outcomes, (C.length:Rat) ≤ B x-3*indicator (decide (0<n x))) :
    (C.length:Rat) ≤ max (14*(G.m:Rat)/9) (212*(G.m:Rat)/135-1/3) := by
  let q := D.mean (fun x => indicator (decide (0<n x)))
  let μ := D.mean (fun x => (n x:Rat))
  have pos : 0 ≤ q := by
    have hh := D.mono (f:=fun _ => 0) (g:=fun x => indicator (decide (0<n x))) (by
      intro x _; cases decide (0<n x) <;> simp [indicator] <;> grind)
    simpa [q] using hh
  have active : μ ≤ (p:Rat)*q := by
    rw [← Distribution.scale]
    apply D.mono; intro x hx
    by_cases h : 0<n x
    · have r : (n x:Rat) ≤ (p:Rat) := by exact_mod_cast counts x hx
      simp [h,indicator]; exact r
    · have eq : n x=0 := by omega
      simp [eq,indicator]
  have each (x : α) (hx : x ∈ D.outcomes) : (C.length:Rat) ≤
      14*(G.m:Rat)/9+(2/3)*(n x:Rat)+(-2)*indicator (decide (0<n x)) := by
    have := figure x hx; have := first x hx; have := second x hx; grind
  have cost := D.mono each
  simp only [Distribution.const,Distribution.add,Distribution.scale] at cost
  apply Cubic.connected_additive _ _ μ q _ pos packing mean active
  dsimp [μ,q]; grind

end ShortestCycleCover.Graph
