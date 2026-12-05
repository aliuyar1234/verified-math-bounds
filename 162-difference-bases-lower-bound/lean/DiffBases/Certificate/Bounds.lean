import DiffBases.Certificate.Replay
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace DiffBases.Certificate

noncomputable def decode (a : Int) : ℝ := a / (unit : ℝ)

private theorem round_down (a b : Int) (hb : 0 < b) :
    ((a/b : Int) : ℝ) ≤ (a : ℝ)/b := by
  apply (le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).mpr
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private theorem round_up (a b : Int) (hb : 0 < b) :
    (a : ℝ)/b ≤ ((-((-a)/b) : Int) : ℝ) := by
  have h := round_down (-a) b hb
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

private theorem unit_pos : 0 < unit := by decide
private theorem real_unit_pos : (0 : ℝ) < unit := by exact_mod_cast unit_pos

theorem mul_sound (a b : Int) : decode (mul a b) ≤ decode a * decode b := by
  have h := round_down (a*b) unit unit_pos
  unfold mul decode
  push_cast at h
  have hu := real_unit_pos
  field_simp at h ⊢
  linarith

theorem mulUp_sound (a b : Int) : decode a * decode b ≤ decode (mulUp a b) := by
  have h := round_up (a*b) unit unit_pos
  have e : -(a*b) = -a*b := by ring
  rw [e] at h
  unfold mulUp decode
  push_cast at h ⊢
  have hu := real_unit_pos
  field_simp at h ⊢
  linarith

theorem div_sound (a b : Int) (hb : 0 < b) : decode (div a b) ≤ decode a / decode b := by
  have h := round_down (a*unit) b hb
  unfold div decode
  push_cast at h
  have hu := real_unit_pos
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  field_simp at h ⊢
  nlinarith [mul_nonneg hu.le (sub_nonneg.mpr h)]

theorem divUp_sound (a b : Int) (hb : 0 < b) : decode a / decode b ≤ decode (divUp a b) := by
  have h := round_up (a*unit) b hb
  rw [← neg_mul] at h
  unfold divUp decode
  push_cast at h ⊢
  have hu := real_unit_pos
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  field_simp at h ⊢
  nlinarith [mul_nonneg hu.le (sub_nonneg.mpr h)]

theorem sqrtUp_sound (a : Int) (ha : 0 ≤ a) : Real.sqrt (decode a) < decode (sqrtUp a) := by
  let n := (a*unit).toNat
  have h := Nat.lt_succ_sqrt n
  have he : (n : Int) = a*unit := Int.toNat_of_nonneg (mul_nonneg ha unit_pos.le)
  have hc : (n : ℝ) = (a : ℝ)*unit := by exact_mod_cast he
  have hm : (n : ℝ) < ((n.sqrt : ℝ)+1)*((n.sqrt : ℝ)+1) := by exact_mod_cast h
  rw [hc] at hm
  have hu := real_unit_pos
  apply (Real.sqrt_lt' (by unfold decode sqrtUp; positivity)).mpr
  change (a : ℝ)/unit < ((((n.sqrt : Int)+1 : Int) : ℝ)/unit)^2
  push_cast
  field_simp
  nlinarith

structure Box.Contains (b : Box) (p x : ℝ) : Prop where
  pl : (b.pl : ℝ) ≤ p
  ph : p ≤ b.ph
  xl : (b.xl : ℝ) ≤ x
  xh : x ≤ b.xh

/-- The cuts use closed intervals. Every point in a passing tree either fails
one of the clipping inequalities or lies in a box with a checked witness. -/
theorem Tree.locates (i : Inputs) (t : Tree) (b : Box) {p x : ℝ}
    (hc : b.Contains p x) (ok : t.check i b = true) :
    (∃ q : Box, q.Contains p x ∧ ¬(clip i q).Contains p x) ∨
    (∃ (q : Box) (w : Witness), q.Contains p x ∧ accepted i q w = true) := by
  induction t generalizing b with
  | leaf w =>
    by_cases h : (clip i b).Contains p x
    · have hpl : (clip i b).pl ≤ (clip i b).ph := by exact_mod_cast h.pl.trans h.ph
      have hxl : (clip i b).xl ≤ (clip i b).xh := by exact_mod_cast h.xl.trans h.xh
      exact Or.inr ⟨clip i b,w,h,by simpa [Tree.check,not_lt_of_ge hpl,not_lt_of_ge hxl] using ok⟩
    · exact Or.inl ⟨b,hc,h⟩
  | fork left right il ir =>
    by_cases h : (clip i b).Contains p x
    · let c := clip i b
      have hpl : c.pl ≤ c.ph := by exact_mod_cast h.pl.trans h.ph
      have hxl : c.xl ≤ c.xh := by exact_mod_cast h.xl.trans h.xh
      by_cases hg : 3*(c.ph-c.pl)>c.xh-c.xl
      · let mid := (c.pl+c.ph)/2
        have hok : left.check i {c with ph:=mid} = true ∧
            right.check i {c with pl:=mid} = true := by
          simpa [Tree.check,← show c = clip i b from rfl,not_lt_of_ge hpl,not_lt_of_ge hxl,hg,mid] using ok
        rcases le_total p (mid:ℝ) with hmid | hmid
        · exact il {c with ph:=mid} ⟨h.pl,hmid,h.xl,h.xh⟩ hok.1
        · exact ir {c with pl:=mid} ⟨hmid,h.ph,h.xl,h.xh⟩ hok.2
      · let mid := (c.xl+c.xh)/2
        have hok : left.check i {c with xh:=mid} = true ∧
            right.check i {c with xl:=mid} = true := by
          simpa [Tree.check,← show c = clip i b from rfl,not_lt_of_ge hpl,not_lt_of_ge hxl,hg,mid] using ok
        rcases le_total x (mid:ℝ) with hmid | hmid
        · exact il {c with xh:=mid} ⟨h.pl,h.ph,h.xl,hmid⟩ hok.1
        · exact ir {c with xl:=mid} ⟨h.pl,h.ph,hmid,h.xh⟩ hok.2
    · exact Or.inl ⟨b,hc,h⟩

private theorem mul_fixed_mono {a b c d : Int} (hac : a ≤ c) (hbd : b ≤ d)
    (hb : 0 ≤ b) (hc : 0 ≤ c) : mul a b ≤ mul c d := by
  have h := mul_le_mul hac hbd hb hc
  unfold mul unit
  omega

private theorem fixed_nonneg {a b : Int} (h : 0 ≤ a*b) : 0 ≤ mul a b :=
  Int.ediv_nonneg h unit_pos.le

private theorem decode_mono {a b : Int} (h : a ≤ b) : decode a ≤ decode b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) real_unit_pos.le

private theorem decode_ge_iff {a : Int} {y : ℝ} : y ≤ decode a ↔ y*(unit:ℝ) ≤ a :=
  le_div_iff₀ real_unit_pos

private theorem decode_le_iff {a : Int} {y : ℝ} : decode a ≤ y ↔ (a:ℝ) ≤ y*(unit:ℝ) :=
  div_le_iff₀ real_unit_pos

def guards (i : Inputs) : Bool :=
  0 ≤ i.seedLow && 0 < arc i i.radius &&
    0 < mul (2*mul i.seedLow i.seedLow) (mul i.radius i.radius)

/-- A point satisfying the physical seed-mass and variance inequalities survives
rounding at each clip. A passing tree therefore supplies a witness at that point. -/
theorem replay_locates_witness {i : Inputs} {t : Tree} (ok : replay i t = true)
    (valid : guards i = true) {p x : ℝ} (hlo : decode i.seedLow ≤ p)
    (hhi : p ≤ decode i.upper) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hmass : p ≤ decode (arc i i.radius)*(1-x))
    (hvar : 2*p^2*(decode i.radius)^2*x ≤ decode (moment i i.radius)) :
    ∃ (q : Box) (w : Witness), q.Contains (p*unit) (x*unit) ∧ accepted i q w = true := by
  simp only [guards,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨hs,ha⟩,hd⟩ := valid
  let R := mul i.radius i.radius
  have hr : 0 ≤ R := fixed_nonneg (mul_self_nonneg _)
  have hroot : (Box.mk i.seedLow i.upper 0 unit).Contains (p*unit) (x*unit) :=
    ⟨decode_le_iff.mp hlo,decode_ge_iff.mp hhi,by simpa using mul_nonneg hx real_unit_pos.le,
      by simpa using mul_le_mul_of_nonneg_right hx1 real_unit_pos.le⟩
  apply (t.locates i _ hroot ok).resolve_left
  rintro ⟨b,hb,hno⟩
  apply hno
  let l := max b.pl i.seedLow
  have hl : i.seedLow ≤ l := le_max_right _ _
  have hln : 0 ≤ l := hs.trans hl
  have hlp : (l:ℝ) ≤ p*unit := by
    dsimp [l]; push_cast; exact max_le hb.pl (decode_le_iff.mp hlo)
  have hld := decode_le_iff.mpr hlp
  have hposA : 0 < decode (arc i i.radius) := div_pos (by exact_mod_cast ha) real_unit_pos
  have hmass' : x ≤ 1-decode (div l (arc i i.radius)) := by
    have H := div_sound l _ ha
    have hfrac : decode l/decode (arc i i.radius) ≤ 1-x :=
      (div_le_iff₀ hposA).mpr (by nlinarith)
    linarith
  let d := mul (2*mul l l) R
  have hdpos : 0 < d := lt_of_lt_of_le hd (mul_fixed_mono
    (mul_le_mul_of_nonneg_left (mul_fixed_mono hl hl hs hln) (by decide)) le_rfl hr
    (by have := fixed_nonneg (mul_self_nonneg l); omega))
  have hspos : 0 ≤ decode l := div_nonneg (by exact_mod_cast hln) real_unit_pos.le
  have hd1 := mul_sound (2*mul l l) R
  have hd2 : decode (2*mul l l) ≤ 2*p^2 := by
    have h2 : decode (2*mul l l) = 2*decode (mul l l) := by unfold decode; push_cast; ring
    rw [h2]
    nlinarith [mul_sound l l,mul_self_le_mul_self hspos hld]
  have hR : decode R ≤ (decode i.radius)^2 := by simpa [R,sq] using mul_sound i.radius i.radius
  have hd3 : decode d ≤ 2*p^2*(decode i.radius)^2 := hd1.trans
    (mul_le_mul hd2 hR (div_nonneg (by exact_mod_cast hr) real_unit_pos.le) (by positivity))
  have hdpos' : 0 < decode d := div_pos (by exact_mod_cast hdpos) real_unit_pos
  have hvar' : x ≤ decode (divUp (moment i i.radius) d) := by
    apply le_trans _ (divUp_sound _ _ hdpos)
    apply (le_div_iff₀ hdpos').mpr
    nlinarith [mul_le_mul_of_nonneg_right hd3 hx]
  refine ⟨hlp,?_,hb.xl,?_⟩
  · change p*(unit:ℝ) ≤ ((min b.ph i.upper : Int) : ℝ)
    push_cast; exact le_min hb.ph (decode_ge_iff.mp hhi)
  · change x*(unit:ℝ) ≤ ((min b.xh (min (unit-div l (arc i i.radius)) (divUp (moment i i.radius) d)) : Int) : ℝ)
    push_cast
    refine le_min hb.xh (le_min ?_ (decode_ge_iff.mp hvar'))
    have hu := real_unit_pos
    have he : x ≤ decode (unit-div l (arc i i.radius)) := by
      unfold decode at hmass' ⊢
      push_cast
      rw [sub_div,div_self hu.ne']
      exact hmass'
    simpa using decode_ge_iff.mp he

end DiffBases.Certificate
