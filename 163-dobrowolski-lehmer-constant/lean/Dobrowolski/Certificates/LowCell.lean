import Dobrowolski.Certificates.Interpolation
import Dobrowolski.Certificates.LogIntervals
import Dobrowolski.Reduction

namespace Dobrowolski.Certificates

open Real Set

structure LowCell where
  a : ℚ
  b : ℚ
  intercept : ℚ
  slope : ℚ
  leftPower : ℕ
  rightPower : ℕ
  deriving DecidableEq

def LowCell.line (c : LowCell) (x : ℚ) := c.intercept-c.slope*x

def LowCell.multiplier (c : LowCell) : ℚ :=
  let t := c.line c.b
  1+t/2+t^2/6+t^3/24

def LowCell.target (c : LowCell) : ℚ := max (66012/100000) ((66190/100000)/c.multiplier)

private def profileUpper (x : ℚ) (e : ℕ) : ℚ :=
  if x < 3 then 1/20 else
    ((e*0.6931471808 + logCenter (x/2^e) 10 + logError 10)/x)^3

private def reduced (x : ℚ) (e : ℕ) : Prop := 1 ≤ x/2^e ∧ x/2^e ≤ 2
private instance (x : ℚ) (e : ℕ) : Decidable (reduced x e) := inferInstanceAs (Decidable (_ ∧ _))

def LowCell.valid (c : LowCell) : Prop :=
  c.a ≤ c.b ∧ 0 ≤ c.slope ∧ 0 < c.line c.b ∧
  (3 ≤ c.a → reduced c.a c.leftPower) ∧ (5 ≤ c.a → reduced c.b c.rightPower) ∧
  (if 5 ≤ c.a then c.target*profileUpper c.a c.leftPower < c.line c.a ∧
      c.target*profileUpper c.b c.rightPower < c.line c.b
   else c.target*profileUpper c.a c.leftPower < c.line c.b)

instance (c : LowCell) : Decidable c.valid := by unfold LowCell.valid; infer_instance

private theorem profile_upper {x : ℚ} {e : ℕ} (hx : 3 ≤ x) (h : reduced x e) :
    (log (x:ℝ)/(x:ℝ))^3 ≤ (profileUpper x e:ℝ) := by
  have he : x = 2^e*(x/2^e) := by field_simp
  have hlog := (reduced_log_interval (k := 10) he h.1 h.2).2
  rw [profileUpper,ite_eq_right (not_lt.mpr hx)]
  push_cast at hlog ⊢
  apply (Odd.strictMono_pow (by decide : Odd 3)).monotone
  exact div_le_div_of_nonneg_right hlog (by exact_mod_cast (show (0:ℚ) ≤ x by linarith))

/-- The arithmetic part of one certified witness. Its only mathematical
input is the affine determinant lower bound on this cell. -/
theorem LowCell.sound (c : LowCell) (hc : c.valid) {d : ℕ} (hd : 2 ≤ d) {L : ℝ}
    (hx : log (d:ℝ) ∈ Icc (c.a:ℝ) (c.b:ℝ))
    (hL : (c.intercept:ℝ)-c.slope*log (d:ℝ) ≤ L) :
    (66012:ℝ)/100000*majorant d < L ∧ 1+(66190:ℝ)/100000*majorant d < exp L := by
  obtain ⟨hab,hq,hR,har,hbr,htest⟩ := hc
  let t : ℝ := c.line c.b
  let F : ℝ := c.multiplier
  have ht : 0 < t := by dsimp only [t]; exact_mod_cast hR
  have hF : F = 1+t/2+t^2/6+t^3/24 := by push_cast [F,LowCell.multiplier,t]; rfl
  have hFpos : 0 < F := by rw [hF]; positivity
  have hq' : 0 ≤ (c.slope:ℝ) := by exact_mod_cast hq
  have htL : t ≤ L := by
    apply le_trans _ hL
    dsimp [t,LowCell.line]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hx.2 hq']
  have hT : (c.target:ℝ) = max (66012/100000:ℝ) ((66190/100000)/F) := by
    push_cast [LowCell.target,F]; rfl
  have hTpos : 0 ≤ (c.target:ℝ) := by rw [hT]; exact (by norm_num : (0:ℝ) ≤ 66012/100000).trans (le_max_left ..)
  have hz : (c.target:ℝ)*majorant d < L := by
    apply lt_of_lt_of_le _ hL
    by_cases h5 : 5 ≤ c.a
    · rw [ite_eq_left h5] at htest
      have ha3 : 3 ≤ c.a := by linarith
      have hb3 := ha3.trans hab
      have htest' (v : ℚ) (e : ℕ) (h3 : 3 ≤ v) (hr : reduced v e)
          (hb : c.target*profileUpper v e < c.line v) :
          (c.target:ℝ)*(log (v:ℝ)/v)^3 < c.intercept-c.slope*v := by
        apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (profile_upper h3 hr) hTpos)
        exact_mod_cast hb
      have ha : (3:ℝ) ≤ c.a := by exact_mod_cast ha3
      rw [majorant,ite_eq_right (not_lt.mpr (ha.trans hx.1)),profile]
      exact affine_profile_cell (by exact_mod_cast h5) hx hq' hTpos
        (htest' _ _ ha3 (har ha3) htest.1) (htest' _ _ hb3 (hbr h5) htest.2)
    · rw [ite_eq_right h5] at htest
      have hmain : majorant d ≤ (profileUpper c.a c.leftPower:ℝ) := by
        by_cases ha3 : 3 ≤ c.a
        · have ha : (3:ℝ) ≤ c.a := by exact_mod_cast ha3
          rw [majorant,ite_eq_right (by linarith [hx.1]),profile]
          refine le_trans ((Odd.strictMono_pow (by decide : Odd 3)).monotone
            (log_div_self_antitoneOn (exp_one_lt_three.le.trans ha)
              ((exp_one_lt_three.le.trans ha).trans hx.1) hx.1)) (profile_upper ha3 (har ha3))
        · rw [profileUpper,ite_eq_left (lt_of_not_ge ha3),majorant]
          split
          · norm_num
          · push_cast; exact (profile_lt_one_twentieth hd).le
      calc _ ≤ (c.target:ℝ)*(profileUpper c.a c.leftPower:ℝ) := mul_le_mul_of_nonneg_left hmain hTpos
           _ < t := by dsimp only [t]; exact_mod_cast htest
           _ ≤ _ := by
             dsimp [t,LowCell.line]
             push_cast
             linarith [mul_le_mul_of_nonneg_left hx.2 hq']
  have hlow : (66012/100000:ℝ)*majorant d < L := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (hT ▸ le_max_left ..) (majorant_pos d).le) hz
  have hmeas : ((66190/100000:ℝ)/F)*majorant d < L := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (hT ▸ le_max_right ..) (majorant_pos d).le) hz
  rw [div_mul_eq_mul_div,div_lt_iff₀ hFpos] at hmeas
  have hh := exponential_companion ht.le htL
  rw [← hF] at hh
  exact ⟨hlow,by linarith⟩

/-- Test the endpoints, contiguity and endpoint estimates in one traversal. -/
def validGrid (b : ℚ) : ℚ → List LowCell → Bool
  | _, [] => false
  | a, c::rest => decide (c.a=a ∧ c.valid) &&
    (if rest.isEmpty then decide (c.b=b) else validGrid b c.b rest)

theorem grid_cover (cells : List LowCell) {a b : ℚ} (hg : validGrid b a cells = true)
    {x : ℝ} (hx : x ∈ Icc (a:ℝ) (b:ℝ)) :
    ∃ c ∈ cells, c.valid ∧ x ∈ Icc (c.a:ℝ) (c.b:ℝ) := by
  induction cells generalizing a with
  | nil => simp [validGrid] at hg
  | cons c tail ih =>
    rw [validGrid,Bool.and_eq_true] at hg
    obtain ⟨hl,hc⟩ := of_decide_eq_true hg.1
    by_cases hr : x ≤ c.b
    · exact ⟨c,List.mem_cons_self, hc,hl ▸ hx.1,hr⟩
    · have htail : tail.isEmpty = false := by
        cases tail with
        | nil =>
          have he : c.b = b := of_decide_eq_true (by simpa using hg.2)
          exact False.elim (hr (he ▸ hx.2))
        | cons => rfl
      obtain ⟨w,hw,hv,hm⟩ := ih (by simpa [htail] using hg.2) ⟨le_of_not_ge hr,hx.2⟩
      exact ⟨w,List.mem_cons_of_mem _ hw,hv,hm⟩

end Dobrowolski.Certificates
