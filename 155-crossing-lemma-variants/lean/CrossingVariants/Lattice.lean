import CrossingVariants.Sampling
namespace CrossingVariants

def loss (t : Q) := 4*t-1+(1-t)^4

theorem lattice_secant {h θ : Q} (h₀ : 0 ≤ h) (t₀ : 0 ≤ θ) (t₁ : θ ≤ 1) (z : Int) :
    θ*(h*(θ+z))+h*θ*(1-θ) ≤ max 0 (h*(θ+z)) := by
  by_cases hz : 0 ≤ z
  · have rz : (0 : Q) ≤ z := by exact_mod_cast hz
    have e := Rat.mul_nonneg (Rat.mul_nonneg h₀ (show 0 ≤ 1-θ by grind)) rz
    have eq : h*(θ+z) - (θ*(h*(θ+z))+h*θ*(1-θ)) = h*(1-θ)*z := by grind
    grind
  · have rz : (z : Q) ≤ -1 := by
      have ri := (Rat.intCast_le_intCast (a := z) (b := -1)).mpr (by omega)
      exact ri
    have e := Rat.mul_nonneg (Rat.mul_nonneg h₀ t₀) (show 0 ≤ -(1+(z : Q)) by grind)
    have eq : -(θ*(h*(θ+z))+h*θ*(1-θ)) = h*θ*(-(1+(z : Q))) := by grind
    grind

theorem hit_union_bound {t : Q} (hl : 0 ≤ t) (hu : t ≤ 1) (k : Nat) :
    1-(1-t)^k ≤ (k : Q)*t := by
  induction k with
  | zero => simp; grind
  | succ k ih =>
    have u := pow_antitone (p := 1-t) (by grind) (by grind) (Nat.zero_le k)
    have e := Rat.mul_le_mul_of_nonneg_right u hl
    rw [Rat.pow_succ]; grind

theorem loss_mono {t : Q} (hl : 0 ≤ t) (hu : t ≤ 1) {k j : Nat} (le : k ≤ j) :
    (k : Q)*t-1+(1-t)^k ≤ (j : Q)*t-1+(1-t)^j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  induction d with
  | zero => exact Rat.le_refl
  | succ d ih =>
    have u := pow_antitone (p := 1-t) (by grind) (by grind) (Nat.zero_le (k+d))
    have e := Rat.mul_le_mul_of_nonneg_right u hl
    rw [Nat.add_succ,Rat.pow_succ]; grind

theorem four_endpoint_loss {t : Q} (hl : 0 ≤ t) (hu : t ≤ 1) {k : Nat} (hk : k ≤ 4) :
    (k : Q)*t-(1-(1-t)^k) ≤ loss t := by
  have := loss_mono hl hu hk; unfold loss; grind

def latticeD (θ t : Q) := 1-4*θ*t+loss t
def latticeA (a θ t : Q) := a*(1-2*θ*t)/latticeD θ t
def latticeB (b h θ t : Q) := (b-θ*t*(b+h*(1-θ)))/latticeD θ t

/-- Finite endpoint-incidence ledger for the eligible vertices. Each mask
now contains just the eligible endpoints of an object. Vertices have size
zero or one. Double-count identities equate the two ways of counting incidences. -/
structure LatticeIncidences (n : Nat) (a b h θ : Q) where
  vertices : List (Mask n)
  edges : List (Mask n)
  crossings : List (Mask n)
  /-- Gain is attached to each vertex occurrence, so store its full data separately. -/
  stats : List (Nat × Nat)
  vertexCount : stats.length = vertices.length
  lattice : ∀ s ∈ stats, ∃ z : Int, (s.2 : Q)-a*s.1+b = h*(θ+z)
  edgeHandshake : total stats (fun s => (s.1 : Q)) = 2*edges.length
  crossingHandshake : total stats (fun s => (s.2 : Q)) = 4*crossings.length
  eligibleHandshake :
    total stats (fun s => max 0 ((s.2 : Q)-a*s.1+b)) =
      total crossings (fun w => (size n w : Q))-a*total edges (fun w => (size n w : Q))+
        b*total vertices (fun w => (size n w : Q))
  vertexSize : ∀ w ∈ vertices, size n w ≤ 1
  crossingSize : ∀ w ∈ crossings, size n w ≤ 4

theorem vertex_integrality {a b h θ t : Q} (D : LatticeIncidences n a b h θ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (denom : 0 < latticeD θ t)
    (line : ∀ s, a*observed D.edges s-b*observed D.vertices s ≤ observed D.crossings s) :
    latticeA a θ t * D.edges.length - latticeB b h θ t * D.vertices.length ≤ D.crossings.length := by
  let sz := fun (w : Mask n) => (size n w : Q)
  let survive := fun (w : Mask n) => (1-t)^(size n w)
  have ex := expect_mono (p := 1-t) (by grind) (by grind) n line
  have el := expect_linear (1-t) a (-b) n (observed D.edges) (observed D.vertices)
  have el' : expect (1-t) n (fun s => a*observed D.edges s-b*observed D.vertices s) =
      a*expect (1-t) n (observed D.edges)-b*expect (1-t) n (observed D.vertices) := by
    simpa only [Rat.sub_eq_add_neg, Rat.neg_mul] using el
  rw [el',expected_observed,expected_observed,expected_observed] at ex
  have sumAffine (ls : List (Mask n)) (c z : Q) :
      total ls (fun w => c+z*sz w) = c*ls.length+z*total ls sz := by
    have := total_linear ls c z (fun _ => 1) sz; simpa [total_const] using this
  have edge := total_mono D.edges (f := fun w => 1+(-t)*sz w) (g := survive)
    (by intro w _; have := hit_union_bound ht ht' (size n w); dsimp [sz,survive]; grind)
  have cross := total_mono D.crossings (f := survive) (g := fun w => (1+loss t)+(-t)*sz w)
    (by intro w hw; have := four_endpoint_loss ht ht' (D.crossingSize w hw); dsimp [sz,survive]; grind)
  have vertex := total_congr D.vertices (f := survive) (g := fun w => 1+(-t)*sz w) (by
    intro w hw; have := D.vertexSize w hw
    have cases' : size n w = 0 ∨ size n w = 1 := by omega
    rcases cases' with e|e <;> simp [survive,sz,e] <;> grind)
  rw [sumAffine] at edge cross vertex
  let g := fun s : Nat × Nat => (s.2 : Q)-a*s.1+b
  have pos := total_mono D.stats (f := fun s => θ*g s+h*θ*(1-θ)) (g := fun s => max 0 (g s)) (by
    intro s hs; obtain ⟨z,hz⟩ := D.lattice s hs; change θ*((s.2 : Q)-a*s.1+b)+_ ≤ _
    dsimp only [g]; rw [hz]; exact lattice_secant hh hθ hθ' z)
  have sumG (ls : List (Nat × Nat)) : total ls (fun s => θ*g s+h*θ*(1-θ)) =
      θ*(total ls (fun s => (s.2 : Q))-a*total ls (fun s => (s.1 : Q))+b*ls.length)+
      h*θ*(1-θ)*ls.length := by
    induction ls with
    | nil => simp; grind
    | cons s ls ih => simp only [total_cons,List.length_cons]; rw [ih]; dsimp [g]; grind
  rw [sumG,D.edgeHandshake,D.crossingHandshake,D.vertexCount] at pos
  change _ ≤ total D.stats (fun s => max 0 ((s.2 : Q)-a*s.1+b)) at pos
  rw [D.eligibleHandshake] at pos
  have weighted := Rat.mul_le_mul_of_nonneg_left pos ht
  have charged := Rat.mul_le_mul_of_nonneg_left edge ha
  change a*total D.edges survive-b*total D.vertices survive ≤ total D.crossings survive at ex
  rw [vertex] at ex
  apply Rat.le_of_mul_le_mul_right (c := latticeD θ t) _ denom
  have hn : latticeD θ t ≠ 0 := by grind
  have A := Rat.div_mul_cancel (a := a*(1-2*θ*t)) hn
  have B := Rat.div_mul_cancel (a := b-θ*t*(b+h*(1-θ))) hn
  have eq : (latticeA a θ t*D.edges.length-latticeB b h θ t*D.vertices.length)*latticeD θ t =
      a*(1-2*θ*t)*D.edges.length-(b-θ*t*(b+h*(1-θ)))*D.vertices.length := by
    unfold latticeA latticeB; grind
  rw [eq]; unfold latticeD; dsimp only [sz] at *; grind
end CrossingVariants
