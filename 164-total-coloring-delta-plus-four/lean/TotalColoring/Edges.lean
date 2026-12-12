module

public import TotalColoring.Vizing

/-!
# Passing between unordered edges and symmetric matrices

All colorings in the statements use the actual edge subtype of the given
simple graph. The proofs work with symmetric matrices. This interface checks
both conversions at an arbitrary common endpoint.
-/

@[expose] public section
namespace TotalColoring.Edges
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

def Represents (ψ : G.edgeSet → Fin k) (c : V → V → ℕ) : Prop :=
  ∀ (e : G.edgeSet) (x y : V), e.val = s(x, y) → (ψ e).val = c x y

theorem endpoints (e : G.edgeSet) : ∃ x y, e.val = s(x, y) :=
  Sym2.inductionOn e.val fun x y => ⟨x, y, rfl⟩

theorem from_vertex (e : G.edgeSet) (x : V) (hx : x ∈ e.val) :
    ∃ y, G.Adj x y ∧ e.val = s(x, y) := by
  obtain ⟨a, b, eq⟩ := endpoints e
  have adj := G.mem_edgeSet.mp (show s(a, b) ∈ G.edgeSet from eq ▸ e.prop)
  rw [eq] at hx
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact ⟨b, adj, eq⟩
  · exact ⟨a, adj.symm, eq.trans Sym2.eq_swap⟩

/-- Extend an edge labeling by zero at nonedges. -/
noncomputable def read (ψ : G.edgeSet → Fin k) (x y : V) : ℕ :=
  if h : s(x, y) ∈ G.edgeSet then (ψ ⟨s(x, y), h⟩).val else 0

theorem read_symm (ψ : G.edgeSet → Fin k) (x y : V) : read ψ x y = read ψ y x := by
  let g := fun e => if h : e ∈ G.edgeSet then (ψ ⟨e, h⟩).val else 0
  exact congrArg g Sym2.eq_swap

theorem represents_read (ψ : G.edgeSet → Fin k) : Represents ψ (read ψ) := by
  rintro ⟨e, h⟩ x y eq
  change e = s(x, y) at eq
  subst e
  simp [read, h]

theorem read_eq (ψ : G.edgeSet → Fin k) {x y : V} (h : G.Adj x y) :
    read ψ x y = (ψ ⟨s(x, y), G.mem_edgeSet.mpr h⟩).val :=
  (represents_read ψ _ x y rfl).symm

theorem read_lt (ψ : G.edgeSet → Fin k) {x y : V} (h : G.Adj x y) : read ψ x y < k := by
  rw [read_eq ψ h]
  exact Fin.isLt _

theorem read_proper {ψ : G.edgeSet → Fin k}
    (hψ : ∀ e f : G.edgeSet, e ≠ f → (∃ x, x ∈ e.val ∧ x ∈ f.val) → ψ e ≠ ψ f)
    {x y z : V} (a : G.Adj x y) (b : G.Adj x z) (eq : read ψ x y = read ψ x z) : y = z := by
  rw [read_eq ψ a, read_eq ψ b] at eq
  have same : (⟨s(x, y), G.mem_edgeSet.mpr a⟩ : G.edgeSet) = ⟨s(x, z), G.mem_edgeSet.mpr b⟩ := by
    by_contra ne
    exact hψ _ _ ne ⟨x, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ (Fin.ext eq)
  rcases Sym2.eq_iff.mp (congrArg Subtype.val same) with h | h
  · exact h.2
  · exact h.2.trans h.1

theorem encode (G : SimpleGraph V) (c : V → V → ℕ) (symm : ∀ x y, c x y = c y x)
    (bound : ∀ ⦃x y⦄, G.Adj x y → c x y < k) :
    ∃ ψ : G.edgeSet → Fin k, Represents ψ c := by
  let f := Sym2.lift ⟨c, symm⟩
  have b (e : G.edgeSet) : f e.val < k := by
    obtain ⟨x, y, eq⟩ := endpoints e
    rw [eq]
    exact bound (G.mem_edgeSet.mp (eq ▸ e.prop))
  exact ⟨fun e => ⟨f e.val, b e⟩, fun _ _ _ eq => congrArg f eq⟩

variable {ψ : G.edgeSet → Fin k} {c : V → V → ℕ}

theorem Represents.proper (r : Represents ψ c)
    (loc : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → c x y = c x z → y = z) :
    ∀ e f : G.edgeSet, e ≠ f → (∃ x, x ∈ e.val ∧ x ∈ f.val) → ψ e ≠ ψ f := by
  rintro e f ne ⟨x, xe, xf⟩ eq
  obtain ⟨y, a, ey⟩ := from_vertex e x xe
  obtain ⟨z, b, fz⟩ := from_vertex f x xf
  have same : c x y = c x z := by rw [← r e _ _ ey, ← r f _ _ fz, eq]
  have yz := loc a b same
  subst z
  exact ne (Subtype.ext (ey.trans fz.symm))

theorem Represents.safe (r : Represents ψ c) {φ : V → Fin k}
    (avoid : ∀ ⦃x y⦄, G.Adj x y → c x y ≠ (φ x).val) :
    ∀ (e : G.edgeSet) x, x ∈ e.val → ψ e ≠ φ x := by
  intro e x xe eq
  obtain ⟨y, a, ey⟩ := from_vertex e x xe
  exact avoid a ((r e _ _ ey).symm.trans (congrArg Fin.val eq))

/-- Vizing's matrix coloring on the actual unordered edges of G. -/
theorem vizing [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ ψ : G.edgeSet → Fin (G.maxDegree + 1),
      ∀ e f : G.edgeSet, e ≠ f → (∃ x, x ∈ e.val ∧ x ∈ f.val) → ψ e ≠ ψ f := by
  obtain ⟨c, h⟩ := Vizing.matrix G
  obtain ⟨ψ, r⟩ := encode (k := G.maxDegree + 1) G (fun x y => (c x y).val)
    (fun x y => congrArg Fin.val (h.symm x y)) (fun _ _ _ => Fin.isLt _)
  exact ⟨ψ, r.proper (fun _ _ _ a b eq => h.uniq a b (Fin.ext eq))⟩

end TotalColoring.Edges
