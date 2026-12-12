module

public import Track175.SlopeTransfer

@[expose] public section

noncomputable section
namespace Track175.Occupation
open Rotation MeasureTheory Real Filter Bessel Topology
set_option maxHeartbeats 550000
variable {A : Set Torus} {p : ℝ}

def Moment (A : Set Torus) (p : ℝ) (l : ℕ) (f g : ℝ → ℝ) :=
  ∑' n, momentKernel A p l f g n

def Lim (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :=
  (∀ t, Tendsto (fun u => f u t) (𝓝[≠] 1) (𝓝 (g t))) ∧
  ∃ c : ℝ, ∀ u : ℝ, 1/2 ≤ u → ∀ t, |f u t| ≤ c

theorem Lim.moment {f g : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    (hf : Lim f a) (hg : Lim g b) (hA : MeasurableSet A) (hd : 0 < density A)
    (p : ℝ) (l : ℕ) :
    Tendsto (fun u => Moment A p l (f u) (g u)) (𝓝[≠] 1) (𝓝 (Moment A p l a b)) := by
  obtain ⟨hf,c,hc⟩ := hf
  obtain ⟨hg,d,hd'⟩ := hg
  have he (n : Mode) : Tendsto (fun u => momentKernel A p l (f u) (g u) n)
      (𝓝[≠] 1) (𝓝 (momentKernel A p l a b n)) :=
    (((hf _).const_mul _).mul (hg _)).const_mul _
  have hb : ∀ᶠ u in 𝓝[≠] (1:ℝ), ∀ n : Mode, ‖momentKernel A p l (f u) (g u) n‖ ≤
      weight A n * ((2*l+1:ℝ)*c*d) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with u hu
    intro n
    simp only [momentKernel,Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg _ _),
      abs_of_nonneg (by positivity : 0 ≤ (2*l+1:ℝ))]
    have hp : 0 ≤ c := (abs_nonneg _).trans (hc u hu.le 0)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left (hc _ hu.le _) (by positivity))
        (hd' _ hu.le _) (abs_nonneg _) (by positivity)) (weight_nonneg _ _)
  exact tendsto_tsum_of_dominated_convergence (f := fun u n => momentKernel A p l (f u) (g u) n)
    (g := momentKernel A p l a b) ((weight_sum hA hd).summable.mul_right _) he hb

theorem lim_j (l : ℕ) (r : ℝ) : Lim (fun _ => radialJ l r) (radialJ l r) :=
  ⟨fun _ => tendsto_const_nhds, 1, fun _ _ _ => j_abs _ _⟩

theorem lim_d (l : ℕ) : Lim (radialD l) (slope l) :=
  ⟨fun t => quotient_tendsto l t, 2*slopeBound l, fun _ hu t => quotient_abs l t hu⟩

theorem mixed_limit (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (l : ℕ) (r : ℝ) :
    Tendsto (fun u => E A (proj A p r l * diffField A p l u)) (𝓝[≠] 1)
      (𝓝 (Moment A p l (radialJ l r) (slope l))) := by
  refine ((lim_j l r).moment (lim_d l) hA hd p l).congr ?_
  exact fun u => (sum_cross hA hd p l u r).tsum_eq

theorem square_limit (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (l : ℕ) :
    Tendsto (fun u => E A (diffField A p l u * diffField A p l u)) (𝓝[≠] 1)
      (𝓝 (Moment A p l (slope l) (slope l))) := by
  refine ((lim_d l).moment (lim_d l) hA hd p l).congr ?_
  exact fun u => (sum_square hA hd p l u).tsum_eq

theorem vacant_off (hg : HasGap p A) (l : ℕ)
    (f : ℝ → Sample → ℝ) :
    ∀ᶠ u in 𝓝[≠] (1:ℝ), E A (vacancy A p * (f u * diffField A p l u)) =
      E A (f u * diffField A p l u) := by
  filter_upwards [diff_empty hg l] with u hu
  rw [vacancy,sub_mul,one_mul,mul_comm (f u),← mul_assoc (X A p 0),hu,zero_mul,sub_zero]

end Track175.Occupation
