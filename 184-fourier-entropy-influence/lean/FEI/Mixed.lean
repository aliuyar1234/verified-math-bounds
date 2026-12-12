module

public import FEI.Data

@[expose] public section

noncomputable section
namespace FEI
open Finset Cube
open scoped Classical
variable {a : Cube}

/-- The two slices are h AND B, and g. -/
def mixed (m : ℕ) (B : Fn a) := mux (h m ⊗ₓ B) (g m ⊗ₓ one a)

theorem mixed_two (m : ℕ) {B : Fn a} (hb : Tree B) : TwoBranches (mixed m B) := by
  obtain ⟨hg,hh⟩ := data_tree m
  refine ⟨_,_,Tree.leaf.and (hg.and (one_tree a)), (one_tree bit).and (hh.and hb),?_⟩
  rintro ⟨z,x,y⟩
  cases z <;> simp [mixed,mux,tensor,lit,one]
  linear_combination B y * (data_absorb m x)

theorem mixed_boolean (m : ℕ) {B : Fn a} (hb : Tree B) : Boolean (mixed m B) := by
  obtain ⟨u,v,hu,hv,he⟩ := mixed_two m hb
  intro x
  rw [he]
  rcases hu.boolean x with h₁|h₁ <;> rcases hv.boolean x with h₂|h₂ <;> norm_num [h₁,h₂]

theorem tau_pos (m : ℕ) : 0 < τ m := by unfold τ; positivity

theorem mixed_I (m : ℕ) {B : Fn a} (hb : Tree B) (hbig : 8 ≤ τ m * I B) :
    0 < I (mixed m B) ∧ I (mixed m B) ≤ τ m * I B := by
  have hg := (data_tree m).1.boolean
  have hh := (data_tree m).2.boolean
  have ho := (one_tree a).boolean
  have hu := I_mux_bound (hh.tensor hb.boolean) (hg.tensor ho)
  have he : I (one a) = 0 := I_one a
  rw [and_I hh hb.boolean,and_I hg ho,he,one_avg,(data_avg m).2] at hu
  have h₁ := mul_le_mul_of_nonneg_right hb.boolean.bounds.2 (I_nn (h m))
  have h₂ := mul_nonneg hb.boolean.bounds.1 (I_nn (h m))
  have ⟨h₃,h₄⟩ := data_I_bound m
  unfold mixed
  refine ⟨?_,by linarith⟩
  rw [I_mux,and_I hh hb.boolean,(data_avg m).2]
  have h₅ : 0 ≤ avg (c := data m ⊗ᶜ a)
      (fun x => ((g m ⊗ₓ one a) x - (h m ⊗ₓ B) x)^2) :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  linarith [I_nn (g m ⊗ₓ one a)]

theorem mixed_law (m : ℕ) {B : Fn a} (hb : Tree B) (s : (data m).X) :
    power (mixed m B) (false,s,a.nil) = ((τ m * avg B + hat (g m) s)/2)^2 ∧
    upper (power (mixed m B)) (false,s,a.nil) =
      (upper (power (h m)) s * avg B + upper (power (g m)) s)/2 ∧
    upper (power (h m)) s * I B / 8 ≤ extra (power (mixed m B)) (false,s,a.nil) := by
  unfold mixed
  refine ⟨?_,?_,?_⟩
  · rw [power,(hat_mux _ _ _).1,hat_tensor,hat_tensor,hat_nil,hat_nil,one_avg,
        (data_law m s).1,mul_one]
  · rw [upper_mux,power_tensor,power_tensor,upper_tensor,upper_tensor,
        upper_nil,upper_nil,mass hb.boolean,mass (one_tree a).boolean,one_avg,mul_one]
  · apply le_trans _ (extra_mux _ _ _)
    rw [power_tensor,extra_tensor,extra_nil,I_eq]
    linarith only [mul_nonneg (extra_nn (power_nn (h m)) s)
      (upper_nn (power_nn B) a.nil)]

def pay (p : Fn a) (s : a.X) := p s * (extra p s / upper p s)

theorem pay_nn (f : Fn a) (s : a.X) : 0 ≤ pay (power f) s :=
  mul_nonneg (power_nn _ _) (div_nonneg (extra_nn (power_nn _) _) (upper_nn (power_nn _) _))

theorem mixed_pay (m : ℕ) {B : Fn a} (hb : Tree B) (s : (data m).X) :
    τ m * I B / 4 * ((|hat (g m) s| + hat (g m) s)/2) ≤
      4 * pay (power (mixed m B)) (false,s,a.nil) := by
  rcases le_or_gt (hat (g m) s) 0 with hn|hn
  · rw [abs_of_nonpos hn,neg_add_cancel,zero_div,mul_zero]
    exact mul_nonneg (by norm_num) (pay_nn _ _)
  obtain ⟨_,he,hp⟩ := data_law m s
  obtain ⟨hw,hu,hx⟩ := mixed_law m hb s
  have ht := tau_pos m
  have hi := I_nn B
  have hh := mul_nonneg ht.le hb.boolean.bounds.1
  rw [abs_of_pos hn] at he ⊢
  have he' : upper (power (g m)) s =
      hat (g m) s * upper (power (h m)) s / τ m := (eq_div_iff ht.ne').mpr he
  rw [he'] at hu
  have hq : 0 < upper (power (mixed m B)) (false,s,a.nil) := by
    rw [hu]
    have := hb.boolean.bounds.1
    positivity
  have hk : 0 < τ m * avg B + hat (g m) s := by linarith
  unfold pay
  calc
    _ ≤ τ m * I B / 4 * (τ m * avg B + hat (g m) s) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 4 * (power (mixed m B) (false,s,a.nil) *
          ((upper (power (h m)) s * I B / 8) /
          upper (power (mixed m B)) (false,s,a.nil))) := by
      rw [hw,hu]
      have hden : (upper (power (h m)) s * avg B +
          hat (g m) s * upper (power (h m)) s / τ m)/2 =
          upper (power (h m)) s * (τ m * avg B + hat (g m) s) / (2 * τ m) := by
        field_simp
      rw [hden]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hx hq.le) (power_nn _ _)) (by norm_num)

theorem mixed_M (m : ℕ) (hm : 2 ≤ m) {B : Fn a} (hb : Tree B) :
    (3/2:ℝ)^m / 16 * (τ m * I B) ≤ M (mixed m B) := by
  let f := mixed m B
  let u := bit ⊗ᶜ data m ⊗ᶜ a
  let term : Fn u := fun s => if s = u.nil then 0 else pay (power f) s
  have hn (s : u.X) : 0 ≤ term s := by unfold term; split; exact le_rfl; exact pay_nn _ _
  apply le_trans _ (plus_le_M (mixed_boolean m hb))
  calc
    _ = τ m * I B / 4 * ((3/2:ℝ)^m / 4) := by ring
    _ ≤ τ m * I B / 4 * (∑ s, if s = (data m).nil then 0 else
        (|hat (g m) s| + hat (g m) s)/2) :=
      mul_le_mul_of_nonneg_left (good_mass m hm)
        (div_nonneg (mul_nonneg (tau_pos m).le (I_nn B)) (by norm_num))
    _ ≤ 4 * ∑ s : (data m).X, ∑ t : a.X, term (false,s,t) := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro s _
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun t => term (false,s,t))
          (fun t _ => hn _) (mem_univ a.nil)) (by norm_num : (0:ℝ) ≤ 4))
      by_cases hs : s = (data m).nil
      · rw [ite_eq_left hs,mul_zero]
        exact mul_nonneg (by norm_num) (hn _)
      · have ht : (false,s,a.nil) ≠ u.nil := by simp [u,nil,hs]
        unfold term
        rw [ite_eq_right hs, ite_eq_right ht]
        exact mixed_pay m hb s
    _ ≤ plus f := by
      have hterm : plus f = 4 * ∑ s : (bit ⊗ᶜ data m ⊗ᶜ a).X, term s := by
        unfold plus nonemptyM
        congr 1
        apply sum_congr rfl
        intro s _
        by_cases hs : s = (bit ⊗ᶜ data m ⊗ᶜ a).nil <;> simp [term,hs,pay,u]
      rw [hterm]
      rw [sum_pair (a := bit) (b := data m ⊗ᶜ a),sum_bit,sum_pair (a := data m) (b := a)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (sum_nonneg fun _ _ => hn _)) (by norm_num)

def repeated (m : ℕ) := mixed m (balanced (8*m+12))

theorem reservoir (m : ℕ) : 8 ≤ τ m * I (balanced (8*m+12)) := by
  have hh := balanced_big (2*m+3)
  rw [show 4*(2*m+3) = 8*m+12 by omega] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (tau_pos m).le)
  rw [τ,pow_add,pow_mul,← mul_assoc,← mul_pow]
  norm_num

theorem read_two_family (m : ℕ) (hm : 2 ≤ m) :
    (bit ⊗ᶜ data m ⊗ᶜ full (8*m+12)).n = 1 + (2*m + 2^(8*m+12)) ∧
    TwoBranches (repeated m) ∧ 0 < I (repeated m) ∧
    (3/2:ℝ)^m / 16 * I (repeated m) ≤ M (repeated m) := by
  have ht := balanced_tree (8*m+12)
  obtain ⟨hl,hu⟩ := mixed_I m ht (reservoir m)
  refine ⟨?_,mixed_two m ht,hl,?_⟩
  · change 1 + ((data m).n + (full (8*m+12)).n) = _; rw [data_n,full_n]
  · exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans (mixed_M m hm ht)

theorem read_two_unbounded (C : ℝ) :
    ∃ (a : Cube) (f : Fn a), TwoBranches f ∧ 0 < I f ∧ C * I f < M f := by
  obtain ⟨m,hm⟩ := exists_nat_gt (32*C)
  obtain ⟨_,ht,hi,hM⟩ := read_two_family (m+2) (by omega)
  have he := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/2 by norm_num) (m+2)
  rw [show (1:ℝ)+1/2 = 3/2 by norm_num] at he
  push_cast at he
  have hh : C < (3/2:ℝ)^(m+2) / 16 := by linarith
  exact ⟨_,_,ht,hi,(mul_lt_mul_of_pos_right hh hi).trans_le hM⟩
end FEI
