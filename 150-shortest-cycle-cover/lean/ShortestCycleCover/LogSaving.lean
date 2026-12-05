import ShortestCycleCover.RatTools

namespace ShortestCycleCover.LogSaving

def K (j : Nat) := max 1 (2^(j-1)-3)

theorem K_pos (j : Nat) : 1 ≤ K j := Nat.le_max_left ..
theorem K_le_pow (j : Nat) : K j ≤ 2^(j-1) := by
  have := Nat.two_pow_pos (j-1)
  unfold K; omega

theorem K_mono {i j : Nat} (h : i ≤ j) : K i ≤ K j := by
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2) (show i-1 ≤ j-1 by omega)
  unfold K; omega

/-- All four classes can be translated to zero. -/
theorem class_interval (a b c d z : Nat)
    (lo : z ≤ a ∧ z ≤ b ∧ z ≤ c ∧ z ≤ d) :
    a + 3*z ≤ a+b+c+d ∧ b + 3*z ≤ a+b+c+d ∧
    c + 3*z ≤ a+b+c+d ∧ d + 3*z ≤ a+b+c+d := by omega

/-- Bound the effect on a difference of restoring at most S prefix edges. -/
theorem two_lifts (q S z Δ left right a b : Nat)
    (gap : left+q ≤ right) (prefixA : a ≤ S)
    (low : z ≤ left+a) (high : right+b ≤ z+Δ) : q ≤ S+Δ := by omega

theorem recurrence (q S Δ : Nat) (h : q ≤ S+Δ) : S+q ≤ 2*S+Δ := by omega

theorem iterate (S : Nat → Nat) (Δ r : Nat) (start : S 0=0)
    (step : ∀ i, i<r → S (i+1) ≤ 2*S i+Δ) : S r ≤ (2^r-1)*Δ := by
  have le : S r + Δ ≤ 2^r*Δ := by
    induction r with
    | zero => simp [start]
    | succ r ih =>
      have hr := ih (fun i hi => step i (by omega))
      have hs := step r (by omega)
      rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm (2^r) Δ] at *
      omega
  have hpos := Nat.two_pow_pos r
  rw [Nat.sub_mul, Nat.one_mul]
  omega

theorem choose_stop (S : Nat → Nat) (ℓ Δ limit : Nat)
    (alt : ∀ i, i<limit → ℓ ≤ 4*S i+Δ ∨ S (i+1) ≤ 2*S i+Δ)
    (last : ℓ ≤ 4*S limit+Δ) :
    ∃ r, r ≤ limit ∧ ℓ ≤ 4*S r+Δ ∧ ∀ i, i<r → S (i+1) ≤ 2*S i+Δ := by
  induction limit generalizing S with
  | zero => exact ⟨0, by omega, last, by omega⟩
  | succ limit ih =>
    rcases alt 0 (by omega) with stop | step
    · exact ⟨0, by omega, stop, by omega⟩
    · obtain ⟨r, hr, hend, hsteps⟩ := ih (fun i => S (i+1))
        (fun i hi => alt (i+1) (by omega)) last
      refine ⟨r+1, by omega, hend, ?_⟩
      intro i hi
      cases i with
      | zero => exact step
      | succ i => exact hsteps i (by omega)

/-- With at most three surviving threads there is a missing label. -/
theorem three_labels (xs : List (Fin 4)) (short : xs.length ≤ 3) :
    ∃ a : Fin 4, a ∉ xs := by
  have missing : ∀ a b c : Fin 4, ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by decide
  match xs with
  | [] => exact ⟨0, by simp⟩
  | [a] => obtain ⟨d,h,_,_⟩ := missing a a a; exact ⟨d, by simp [h]⟩
  | [a,b] => obtain ⟨d,h,i,_⟩ := missing a b b; exact ⟨d, by simp [h,i]⟩
  | [a,b,c] => obtain ⟨d,h,i,j⟩ := missing a b c; exact ⟨d, by simp [h,i,j]⟩
  | a::b::c::d::xs => simp at short

theorem K_formula {j : Nat} (h : 3 ≤ j) : K j = 4*(2^(j-3)-1)+1 := by
  have hr : j-1=(j-3)+2 := by omega
  have pos := Nat.two_pow_pos (j-3)
  unfold K; rw [hr, Nat.pow_add]; simp; omega

theorem local_gain (S : Nat → Nat) (ℓ Δ j : Nat) (start : S 0=0)
    (alt : ∀ i, i<j-3 → ℓ ≤ 4*S i+Δ ∨ S (i+1) ≤ 2*S i+Δ)
    (terminal : ℓ ≤ 4*S (j-3)+Δ) : ℓ ≤ K j * Δ := by
  obtain ⟨r,hr,stop,steps⟩ := choose_stop S ℓ Δ (j-3) alt terminal
  have hi := iterate S Δ r start steps
  by_cases small : j<3
  · have eq : r=0 := by omega
    rw [eq, start] at stop
    have := Nat.mul_le_mul_right Δ (K_pos j)
    omega
  · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    have hm := Nat.mul_le_mul_right Δ (show 2^r-1 ≤ 2^(j-3)-1 by omega)
    rw [K_formula (by omega), Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    omega

/-- Natural-number encoding: k = 3g = 5m - 3L. -/
theorem core_implicit (m k v a s : Nat) (vpos : 1 ≤ v)
    (fromCover : m ≤ k*K v) (degree : 3*v+s=2*a)
    (earBound : a+3*s+9 ≤ 6*k) : 2*m ≤ k*2^(4*k-6) := by
  have ve : v ≤ 4*k-6 := by omega
  have hk := Nat.mul_le_mul_left k (K_le_pow v)
  have he : v=v-1+1 := by omega
  have hp : 2^v=2^(v-1)*2 := by conv => lhs; rw [he, Nat.pow_succ]
  have mono := Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by decide : 0 < 2) ve)
  rw [hp, ← Nat.mul_assoc] at mono
  omega

theorem pure_circuit (m : Nat) : 2*m ≤ (2*m)*2^(4*(2*m)-6) := by
  have h := Nat.mul_le_mul_left (2*m) (Nat.two_pow_pos (4*(2*m)-6))
  simpa using h

theorem component_sum (xs : List α) (m k : α → Nat)
    (each : ∀ x ∈ xs, 2*m x ≤ k x*2^(4*k x-6)) :
    2*(xs.map m).sum ≤ (xs.map k).sum*2^(4*(xs.map k).sum-6) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := each x (by simp)
    have ht := ih (fun y hy => each y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    let t := (xs.map k).sum
    have hm (v : Nat) (hv : v ≤ k x+t) :
        v*2^(4*v-6) ≤ v*2^(4*(k x+t)-6) :=
      Nat.mul_le_mul_left v (Nat.pow_le_pow_right (by decide) (by omega))
    have h1 := hm (k x) (by omega)
    have h2 := hm t (by omega)
    change 2*(m x+(xs.map m).sum) ≤ (k x+t)*2^(4*(k x+t)-6)
    change 2*(xs.map m).sum ≤ t*2^(4*t-6) at ht
    rw [Nat.add_mul]
    omega

theorem strict_power (m k : Nat) (pos : 1 ≤ m) (gap : 2*m ≤ k*2^(4*k-6)) :
    m^3 < 2^(13*k-18) := by
  have hk : 2 ≤ k := by
    by_cases h : k < 2
    · have : k=0 ∨ k=1 := by omega
      rcases this with h|h <;> subst k <;> simp at gap <;> omega
    · omega
  let e := 4*k-6
  have he : 13*k-18 = k+3*e := by dsimp [e]; omega
  have hc := Nat.pow_le_pow_left gap 3
  change (2*m)^3 ≤ (k*2^e)^3 at hc
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at hc
  have hpos : 0 < 2^(e*3) := Nat.two_pow_pos _
  have hs := Nat.mul_lt_mul_of_pos_right (cube_lt_eight_pow_two k) hpos
  rw [he, Nat.mul_comm 3 e, Nat.pow_add]
  rw [Nat.mul_assoc 8] at hs
  omega

/-- A witness for the minimum zero count with fixed exterior support. -/
structure ThreadCounts where
  length : Nat
  zeros : Nat
  j : Nat
  prefixSum : Nat → Nat
  start : prefixSum 0=0
  fourMin : 4*zeros ≤ length
  alternative : ∀ i, i<j-3 →
    length ≤ 4*prefixSum i + (length-4*zeros) ∨
    prefixSum (i+1) ≤ 2*prefixSum i + (length-4*zeros)
  terminal : length ≤ 4*prefixSum (j-3)+(length-4*zeros)

theorem factor_gain (cs : List ThreadCounts) (v : Nat) (sizeBound : ∀ c ∈ cs, c.j ≤ v) :
    4*(cs.map ThreadCounts.zeros).sum*K v + (cs.map ThreadCounts.length).sum ≤
      (cs.map ThreadCounts.length).sum*K v := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have h := local_gain _ _ _ _ c.start c.alternative c.terminal
    have mono := Nat.mul_le_mul_right (c.length-4*c.zeros) (K_mono (sizeBound c (by simp)))
    have eq : c.length = (c.length-4*c.zeros)+4*c.zeros := by have := c.fourMin; omega
    have he := congrArg (fun x => x*K v) eq
    simp only [Nat.add_mul, Nat.mul_assoc] at he
    rw [Nat.mul_comm (K v)] at mono
    have tail := ih (fun x hx => sizeBound x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at *
    grind

theorem cover_gain (m L k f z K : Nat)
    (deficit : k+3*L=5*m) (factor : 2*m ≤ 3*f)
    (cover : L+f ≤ 2*m+2*z) (counts : 4*z*K+f ≤ f*K) : m ≤ k*K := by
  have ha := Nat.mul_le_mul_right K cover
  have hb := congrArg (fun v => v*K) deficit
  have hc := Nat.mul_le_mul_right K factor
  grind

theorem exponent_comparison (k : Nat) (h : 2 ≤ k) :
    2^(13*k-18) < 2^(42*k) :=
  Nat.pow_lt_pow_of_lt (by decide) (by omega)

end ShortestCycleCover.LogSaving
