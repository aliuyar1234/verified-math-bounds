import Polya.WeylScaling

noncomputable section
namespace Polya
open Set MeasureTheory Filter Topology

/-- At each sufficiently large radius the normalized bounded spectrum has
the standard Fourier and weak-gradient realization. The domain field in
that record is expressed in the coordinates dilated by the kth frequency. -/
structure BoundedRealization (n k : ℕ) (V eigen : ℝ) (G : Type*)
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] where
  data : DirichletFourierData n k
  eigenfunctions : EigenfunctionRealization data G
  volume_pos : 0<V
  eigen_pos : 0<eigen
  dilation : volume.real data.domain=eigen^((n:ℝ)/2)*V

/-- Early truncations may be empty. Eventually nonempty trial families
suffice for convergence of their min–max values. -/
theorem eventual_minMax_exhaustion {T : Type*} (cost : T → ℝ) (all : Set T) (ball : ℕ → Set T)
    (sub : ∀ R, ball R ⊆ all) (nested : Monotone ball)
    (ne : ∀ᶠ R in atTop, (ball R).Nonempty) (lb : BddBelow (cost '' all))
    (core : ∀ u ∈ all, ∀ ε : ℝ, 0<ε → ∃ R v, v ∈ ball R ∧ cost v < cost u+ε) :
    Tendsto (fun R => minMax cost (ball R)) atTop (𝓝 (minMax cost all)) := by
  obtain ⟨R₀,h₀⟩ := eventually_atTop.mp ne
  let stages := fun i : ℕ => ball (R₀+i)
  have ex := minMax_exhaustion cost all stages (fun i => sub _) (fun i j h => nested (Nat.add_le_add_left h _))
    (fun i => h₀ _ (by omega)) lb (by
      intro u hu ε hε
      obtain ⟨R,v,hv,he⟩ := core u hu ε hε
      exact ⟨R,v,nested (show R≤R₀+R by omega) hv,he⟩)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ex.2 ε hε
  refine ⟨R₀+N,fun i hi => ?_⟩
  have t := hN (i-R₀) (by omega)
  simpa only [stages,show R₀+(i-R₀)=i by omega] using t

/-- The uniform numerical bound passes to the global min–max eigenvalue
by applying it to every bounded truncation and exhausting the form core. -/
theorem finite_domain_bound {n k : ℕ} (Ω : Set (Frequency n))
    (hf : volume Ω ≠ ⊤) (hv : 0 < volume.real Ω) (T : Type*) (cost : T → ℝ)
    (all : Set T) (ball : ℕ → Set T)
    (sub : ∀ R, ball R ⊆ all) (nested : Monotone ball) (ne : ∀ᶠ R in atTop, (ball R).Nonempty)
    (lb : BddBelow (cost '' all))
    (core : ∀ u ∈ all, ∀ ε : ℝ, 0<ε → ∃ R v, v ∈ ball R ∧ cost v < cost u+ε)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (bounded : ∀ᶠ (R : ℕ) in atTop, Nonempty (BoundedRealization n k
      (volume.real (Ω ∩ Metric.ball 0 (R:ℝ))) (minMax cost (ball R)) G))
    {c : ℝ} (cert : ∀ (d : DirichletFourierData n k), EigenfunctionRealization d G →
      c ≤ d.normalizedMass ^ (-(2:ℝ)/n)) :
    c * weylScale n k (volume.real Ω) ≤ minMax cost all := by
  apply weyl_exhaustion volume Ω hf hv (eventual_minMax_exhaustion cost all ball sub nested ne lb core)
  filter_upwards [bounded] with R ⟨s⟩
  exact undo_spectral_dilation s.data s.volume_pos s.eigen_pos s.dilation (cert s.data s.eigenfunctions)

end Polya

