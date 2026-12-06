import CoveringSystems.BandLaw

namespace CoveringSystems.BandSieve
open PrimeIndex

def total (m : Law) := mass m (fun _ => 1)
def event (m : Law) (p : Nat → Bool) := mass m (fun d => flag (p d))

private theorem constant_mass (m : Law) (x : Rat) : mass m (fun _ => x)=total m*x := by
  simpa only [total,Rat.one_mul] using mass_mul_right m (fun _ => 1) x

theorem avg_constant (laws : List Law) (x : Rat) :
    average laws (fun _ => x)=(laws.map total).prod*x := by
  induction laws with
  | nil => simp [average,Rat.one_mul]
  | cons m ms ih =>
    simp only [average,ih,constant_mass,List.map_cons,List.prod_cons,Rat.mul_assoc]

private theorem marked_pos (p : Nat → Bool) (ds : List Nat) (k : Nat) :
    0≤elementary (ds.map (fun d => flag (p d))) k :=
  elementary_nonneg _ (by intro w hw; obtain ⟨d,_,rfl⟩ := List.mem_map.mp hw; unfold flag; split <;> decide) k

private theorem marked_zero (xs : List Rat) : elementary xs 0=1 := by cases xs <;> rfl

theorem mark_count (p : Nat → Bool) (ds : List Nat) (k : Nat) :
    flag (decide (k≤ds.countP p)) ≤ elementary (ds.map (fun d => flag (p d))) k := by
  induction ds generalizing k with
  | nil => cases k <;> simp [flag,elementary]
  | cons d ds ih =>
    cases k with
    | zero => simp [flag,marked_zero]
    | succ k =>
      rw [List.map_cons,elementary,List.countP_cons]
      cases h : p d
      · simp only [Bool.false_eq_true,ite_false,flag,Rat.zero_mul,Rat.add_zero,Nat.add_zero]
        exact ih (k+1)
      · have rest := marked_pos p ds (k+1)
        have tail := ih k
        simp only [ite_true,flag,Rat.one_mul,Nat.succ_le_succ_iff] at *; grind only

theorem factorial_moment (laws : List Law) (p : Nat → Bool) (k : Nat) :
    average laws (fun ds => elementary (ds.map (fun d => flag (p d))) k)=
      coeff (laws.map (fun m => (total m,event m p))) k := by
  induction laws generalizing k with
  | nil => cases k <;> rfl
  | cons m ms ih =>
    cases k with
    | zero =>
      simp only [marked_zero,avg_constant,List.map_cons,List.prod_cons,coeff]
      have h := ih 0; simp only [marked_zero,avg_constant,Rat.mul_one] at h; rw [← h,Rat.mul_one]
    | succ k =>
      let C (k : Nat) := coeff (ms.map (fun m => (total m,event m p))) k
      have step (d : Nat) : average ms (fun ds => elementary ((d::ds).map (fun d => flag (p d))) (k+1))=
          C (k+1)+flag (p d)*C k := by
        simp only [List.map_cons,elementary,Rat.mul_comm (flag (p d)),avg_add,avg_scale,ih,C]
      change mass m (fun d => average ms (fun ds => elementary ((d::ds).map (fun d => flag (p d))) (k+1))) = _
      rw [funext step,mass_add,constant_mass,mass_mul_right]
      rfl

private theorem event_nonneg (m : Law) (h : Positive m) (p : Nat → Bool) : 0≤event m p := by
  have H := mass_mono h (f := fun _ => 0) (g := fun d => flag (p d)) (by intro d; unfold flag; split <;> decide)
  have Z := constant_mass m 0; rw [Rat.mul_zero] at Z; rwa [Z] at H

private theorem prod_nonnegative (xs : List Rat) (h : ∀ x∈xs,0≤x) : 0≤xs.prod := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact Rat.mul_nonneg (h _ (by simp)) (ih (fun q hq => h q (by simp [hq])))

private theorem add_sums (xs : List α) {f g : α → Rat} (h : ∀ x∈xs, f x≤g x) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have H := ih (fun q hq => h q (by simp [hq]))
    have A := h x (by simp); simp only [List.map_cons,List.sum_cons]; grind only

private theorem pow_mono {x y : Rat} (hx : 0≤x) (le : x≤y) (k : Nat) : x^k≤y^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have H := Rat.mul_le_mul_of_nonneg_right ih hx
    have I := Rat.mul_le_mul_of_nonneg_left le (Rat.pow_nonneg (n:=k) (Rat.le_trans hx le))
    rw [Rat.pow_succ,Rat.pow_succ]; grind only

theorem many_events (laws : List Law) (p : Nat → Bool) (k : Nat)
    (pos : ∀ m∈laws, Positive m) (norm : ∀ m∈laws, 1≤total m) {M U : Rat}
    (prod : (laws.map total).prod≤M) (bound : (laws.map (fun m => event m p)).sum≤U) :
    (factorial k : Rat)*average laws (fun ds => flag (decide (k≤ds.countP p))) ≤ M*U^k := by
  let pairs := laws.map (fun m => (total m,event m p))
  let ratios := pairs.map (fun x => x.2/x.1)
  have pp (x : Rat × Rat) (hx : x∈pairs) : 0<x.1 := by
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx; have := norm m hm; grind only
  have rn (x : Rat) (hx : x∈ratios) : 0≤x := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hv
    have h := norm m hm
    exact Rat.mul_nonneg (event_nonneg m (pos m hm) p) (Rat.le_of_lt (Rat.inv_pos.mpr (by grind only)))
  have rnSum : 0≤ratios.sum := by
    have H (zs : List Rat) (h : ∀ z∈zs,0≤z) : 0≤zs.sum := by
      induction zs with
      | nil => decide
      | cons z zs ih => exact Rat.add_nonneg (h _ (by simp)) (ih (fun q hq => h q (by simp [hq])))
    exact H _ rn
  have sumU : ratios.sum≤U := by
    refine Rat.le_trans ?_ bound
    dsimp [ratios,pairs]; rw [List.map_map]; apply add_sums
    intro m hm
    have h := norm m hm
    have posM : 0<total m := by grind only
    have T := Rat.mul_le_mul_of_nonneg_left h (event_nonneg m (pos m hm) p)
    apply Rat.le_of_mul_le_mul_right _ posM
    change (event m p/total m)*total m≤event m p*total m
    rw [Rat.div_mul_cancel (Rat.ne_of_gt posM)]; simpa only [Rat.mul_one] using T
  have prod0 : 0≤(laws.map total).prod := prod_nonnegative _ (by
    intro x hx; obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx; have := norm m hm; grind only)
  have M0 := Rat.le_trans prod0 prod
  have lower := avg_mono laws pos _ _ (fun ds => mark_count p ds k)
  rw [factorial_moment,coeff_exact pairs pp] at lower
  have eq : (pairs.map Prod.fst).prod=(laws.map total).prod := by simp [pairs,List.map_map,Function.comp_def]
  rw [eq] at lower
  change _ ≤ (laws.map total).prod*elementary ratios k at lower
  have H1 := Rat.mul_le_mul_of_nonneg_left lower (Rat.natCast_nonneg (a:=factorial k))
  have H2 := Rat.mul_le_mul_of_nonneg_left (factorial_bound ratios rn k) prod0
  have H3 := Rat.mul_le_mul_of_nonneg_right prod (Rat.pow_nonneg (n:=k) rnSum)
  have H4 := Rat.mul_le_mul_of_nonneg_left (pow_mono rnSum sumU k) M0
  grind only

end CoveringSystems.BandSieve
