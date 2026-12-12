module

public import FEI.SliceMass

/-! Skipping the last d coordinates of the mask projects the function
onto its average over those coordinates. Apply the two antichain bounds
in each fiber, then average the resulting linear inequalities. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real
open scoped Classical
variable {a b : Cube} {u v : Fn a}

theorem gapTail_nn (g : Fn a) (d : ℕ) : 0 ≤ gapTail g d := by
  apply sum_nonneg
  intro s _
  split
  · exact power_nn _ _
  · exact le_rfl

theorem gapTail_anti (g : Fn a) : Antitone (gapTail g) := by
  intro d e h
  apply sum_le_sum
  intro s _
  by_cases hs : e ≤ skipCount a 0 s
  · simp [hs,h.trans hs]
  rw [ite_eq_right hs]
  split
  · exact power_nn _ _
  · exact le_rfl

theorem gapTail_zero (h : SwapSlice u v) : gapTail (diff u v) 0 = avg v - avg u := by
  simp only [gapTail,Nat.zero_le,ite_true,parseval,h.diffSq,avg_sub]

private theorem skip_bound (ha : Ladder a) (s : a.X) :
    skipCount a 0 s ≤ a.n ∧ (a.n ≤ skipCount a 0 s ↔ s = a.nil) := by
  induction ha with
  | start => cases s; simp [skipCount,n,nil]
  | @step a _ ih =>
    obtain ⟨s,z⟩ := s
    cases z
    · simpa [skipCount,n,nil] using ih s
    · simp [skipCount,n,nil]

theorem gapTail_end (ha : Ladder a) (u v : Fn a) :
    gapTail (diff u v) a.n = (avg v - avg u)^2 := by
  simp only [gapTail,fun s => (skip_bound ha s).2]
  have he : avg (diff u v) = avg v - avg u := avg_sub v u
  simp [power,he]

private theorem jump_sum {k m : ℕ} (h : k ≤ m) :
    -log (qGap k) = log 2 +
      ∑ j ∈ range m, if j+1 ≤ k then gapJump (j+1) else 0 := by
  induction m generalizing k with
  | zero =>
    have : k = 0 := by omega
    simp [this,qGap_first.1,log_inv]
  | succ m ih =>
    rw [sum_range_succ]
    rcases eq_or_lt_of_le h with rfl|h'
    · have he : -log (qGap m) =
          log 2 + (∑ j ∈ range m, if j+1 ≤ m+1 then gapJump (j+1) else 0) := by
        rw [ih (k := m) le_rfl]
        congr 1
        apply sum_congr rfl
        intro i hi
        have hi' : i+1 ≤ m := mem_range.mp hi
        rw [ite_eq_left hi',ite_eq_left (hi'.trans (Nat.le_succ m))]
      rw [ite_eq_left le_rfl,← add_assoc,← he,
          gapJump,Nat.succ_sub_one,log_div (qGap_pos _).ne' (qGap_pos _).ne']
      ring
    · rw [ite_eq_right h'.not_ge,add_zero]
      exact ih (Nat.le_of_lt_succ h')

theorem localGap_eq (ha : Ladder a) (h : SwapSlice u v) :
    localGap u v = log 2 * (avg v - avg u) +
      ∑ j ∈ range a.n, gapJump (j+1) * gapTail (diff u v) (j+1) := by
  rw [← gapTail_zero h]
  simp only [localGap,gapTail,Nat.zero_le,ite_true,mul_sum]
  rw [sum_comm (s := range a.n),← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rw [jump_sum (skip_bound ha s).1,mul_add,mul_sum,mul_comm _ (log 2)]
  congr 1
  apply sum_congr rfl
  intro j _
  split <;> simp [mul_comm]

private def eraseLast (g : Fn (a ⊗ᶜ bit)) : Fn a :=
  fun x => avg (c := bit) fun z => g (x,z)

private theorem gapTail_step (g : Fn (a ⊗ᶜ bit)) (d : ℕ) :
    gapTail g (d+1) = gapTail (eraseLast g) d := by
  rw [gapTail,gapTail,sum_pair]
  apply sum_congr rfl
  intro s _
  have hh : hat g (s,false) = hat (eraseLast g) s := by
    apply (hat_pair g s bit.nil).trans
    apply congrArg (fun f : Fn a => hat f s)
    funext x
    exact hat_nil (a := bit) (fun z => g (x,z))
  rw [sum_bit]
  simp [skipCount,power,hh]

private def projTail (g : Fn (a ⊗ᶜ b)) : Fn a :=
  fun x => avg (c := b) fun y => g (x,y)

private def moveBit (g : Fn ((a ⊗ᶜ bit) ⊗ᶜ b)) : Fn (a ⊗ᶜ bit ⊗ᶜ b) :=
  fun (x,z,y) => g ((x,z),y)

private theorem proj_move (g : Fn ((a ⊗ᶜ bit) ⊗ᶜ b)) :
    projTail (moveBit g) = eraseLast (projTail g) := by
  funext x
  exact avg_pair (a := bit) (b := b) (fun y => g ((x,y.1),y.2))

private theorem avg_move (g : Fn ((a ⊗ᶜ bit) ⊗ᶜ b)) : avg (moveBit g) = avg g := by
  rw [avg_pair (moveBit g),avg_pair g]
  change avg (projTail (moveBit g)) = avg (projTail g)
  rw [proj_move]
  exact (avg_pair (projTail g)).symm

private theorem swap_move {u v : Fn ((a ⊗ᶜ bit) ⊗ᶜ b)} (h : SwapSlice u v) :
    SwapSlice (moveBit u) (moveBit v) := by
  refine ⟨fun ⟨x,z,y⟩ => h.low ((x,z),y),fun ⟨x,z,y⟩ => h.high ((x,z),y),
    fun ⟨x,z,y⟩ => h.mono ((x,z),y),?_⟩
  rintro ⟨x,z,y⟩ ⟨w,r,s⟩ ⟨h₁,h₂,h₃⟩ hn
  apply h.swap ((x,z),y) ((w,r),s) ⟨⟨h₁,h₂⟩,h₃⟩
  simpa only [ne_eq,Prod.mk.injEq,and_assoc] using hn

private theorem swap_fiber {u v : Fn (a ⊗ᶜ b)} (h : SwapSlice u v) (x : a.X) :
    SwapSlice (a := b) (fun y => u (x,y)) (fun y => v (x,y)) :=
  ⟨fun y => h.low (x,y),fun y => h.high (x,y),fun y => h.mono (x,y),
   fun s t hst hn => h.swap (x,s) (x,t) ⟨sub_self a x,hst⟩
     (fun he => hn (congrArg Prod.snd he))⟩

private theorem projected_bound (ha : Ladder a) {u v : Fn (a ⊗ᶜ b)}
    (h : SwapSlice u v) (d : ℕ) (hd : d ≤ a.n) (r A : ℝ)
    (H : ∀ {c : Cube} {f g : Fn c}, c.n = d + b.n → SwapSlice f g →
      (avg g - avg f)^2 ≤ r * (avg g - avg f) + A * avg f) :
    gapTail (projTail (diff u v)) d ≤ r * (avg v - avg u) + A * avg u := by
  induction d generalizing a b with
  | zero =>
    simp only [gapTail,Nat.zero_le,ite_true,parseval]
    rw [avg_pair v,avg_pair u,← avg_sub,← avg_mul,← avg_mul,← avg_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro x _
    simp only [projTail,diff,avg_sub]
    exact H (Nat.zero_add _).symm (swap_fiber h x)
  | succ d ih =>
    cases ha with
    | start => simp [n] at hd
    | @step a ha =>
      have hm := ih ha (swap_move h) (Nat.le_of_succ_le_succ hd)
        (fun he hs => H (by rw [he,n,n]; omega) hs)
      rw [avg_move,avg_move] at hm
      rw [gapTail_step,← proj_move]
      exact hm

private theorem fiber_bound (ha : Ladder a) (h : SwapSlice u v) {d : ℕ} (hd : d ≤ a.n)
    (r A : ℝ)
    (H : ∀ {c : Cube} {f g : Fn c}, c.n = d → SwapSlice f g →
      (avg g - avg f)^2 ≤ r * (avg g - avg f) + A * avg f) :
    gapTail (diff u v) d ≤ r * (avg v - avg u) + A * avg u := by
  let ext (f : Fn a) : Fn (a ⊗ᶜ unit) := fun x => f x.1
  have he : SwapSlice (ext u) (ext v) := by
    refine ⟨fun x => h.low x.1,fun x => h.high x.1,fun x => h.mono x.1,?_⟩
    rintro ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩ hxy hn
    exact h.swap x y hxy.1 (fun e => hn (Prod.ext e rfl))
  have hh := projected_bound ha he d hd r A (fun hdim hs => H hdim hs)
  have hext (f : Fn a) : avg (ext f) = avg f := by rw [avg_pair]; simp [ext,avg_const]
  have hp : projTail (diff (ext u) (ext v)) = diff u v := by
    funext x
    simp [projTail,ext,diff,avg_const]
  rwa [hext,hext,hp] at hh

theorem gapTail_cap (ha : Ladder a) (h : SwapSlice u v) {d : ℕ} (hd : d ≤ a.n) :
    gapTail (diff u v) d ≤ cap d * (avg v - avg u) := by
  have he := fiber_bound ha h hd (cap d) 0 (by
    intro c f g hc hs
    simpa only [hc,zero_mul,add_zero] using hs.cap_bound)
  simpa only [zero_mul,add_zero] using he

theorem gapTail_slope (ha : Ladder a) (h : SwapSlice u v) {d : ℕ} (hd : d ≤ a.n)
    {A : ℝ} (hA : SlopeOK d A) :
    gapTail (diff u v) d ≤ 1/2^d * (avg v - avg u) + A * avg u := by
  apply fiber_bound ha h hd
  intro c f g hc hs
  rw [← hc] at hA ⊢
  exact hs.slope_bound hA

end FEI
