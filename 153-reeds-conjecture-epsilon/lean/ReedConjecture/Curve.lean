import ReedConjecture.Analysis
namespace Reed.Curve
open Std Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
def n (r : K) := 6*r^2-5*r^3+5*r^4-3*r^5+r^6
def d (r : K) := 2-r+r^2
def smooth (r : K) := r^2/2-r^3/6+r^2*(r-r^2)^2/(6*d r)
def differenceFactor (x d z : K) := (x*(x*(x*(x*(x*(x*(x*12+(d*76+(z*68)))+(d*(d*214+(z*388))+(z*(z*184))))+(d*(d*(d*340+(z*925))+(z*(z*865)))+(z*(z*(z*270)))))+(d*(d*(d*(d*326+(z*1175))+(z*(z*1625)))+(z*(z*(z*1000))))+(z*(z*(z*(z*230))))))+(d*(d*(d*(d*(d*188+(z*838))+(z*(z*1520)))+(z*(z*(z*1375))))+(z*(z*(z*(z*615)))))+(z*(z*(z*(z*(z*108)))))))+(d*(d*(d*(d*(d*(d*60+(z*316))+(z*(z*702)))+(z*(z*(z*825))))+(z*(z*(z*(z*535)))))+(z*(z*(z*(z*(z*180))))))+(z*(z*(z*(z*(z*(z*24))))))))+(d*(d*(d*(d*(d*(d*(d*8+(z*48))+(z*(z*124)))+(z*(z*(z*174))))+(z*(z*(z*(z*140)))))+(z*(z*(z*(z*(z*62))))))+(z*(z*(z*(z*(z*(z*12)))))))))

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem difference_identity (r t : K) :
    n t*d r-n r*d t = (t-r)*differenceFactor r (t-r) (1-t) := by
  unfold n d differenceFactor
  grind

private theorem plus_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a+b := by grind

theorem smooth_numerator (r : K) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 < d r ∧ smooth r*(6*d r) = n r := by
  have hh := overlapRange r hr hr'
  have hd : 0 < d r := by unfold d; grind
  have den : 6*d r ≠ 0 := by grind
  have hh' := Field.div_mul_cancel (x := r^2*(r-r^2)^2) den
  exact ⟨hd,by unfold smooth n; unfold d at *; grind⟩

theorem monotone_smooth (r t : K) (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ 1) :
    smooth r ≤ smooth t := by
  have hd : 0 ≤ t-r := by grind
  have hz : 0 ≤ 1-t := by grind
  have pos : 0 ≤ differenceFactor r (t-r) (1-t) := by
    unfold differenceFactor
    repeat first | assumption | apply plus_nonneg | apply OrderedRing.mul_nonneg | solve | grind
  have p := OrderedRing.mul_nonneg hd pos
  have eq := difference_identity r t
  obtain ⟨R,er⟩ := smooth_numerator r hr (by grind : r ≤ 1)
  obtain ⟨T,et⟩ := smooth_numerator t (by grind : 0 ≤ t) ht
  apply Classical.byContradiction
  intro hn
  have opp := OrderedRing.mul_pos
    (OrderedRing.mul_pos (show 0 < smooth r-smooth t by grind) R) T
  have h : smooth r*(6*d r)*d t-smooth t*(6*d t)*d r = n r*d t - n t*d r := by rw [er,et]
  grind

variable [DecidableLE K]
def positive (x : K) := if 0 ≤ x then x else 0
def continuous (r : K) := smooth r + positive (6*r^2-5)/30 + positive (15*r^2-14)/840
theorem endpoint : continuous (K := K) 1 = 103/280 := by
  unfold continuous smooth positive d
  split <;> split <;> grind

theorem monotone_continuous (r t : K) (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ 1) :
    continuous r ≤ continuous t := by
  have H := monotone_smooth r t hr hrt ht
  have := OrderedRing.mul_nonneg (show 0 ≤ t-r by grind) (show 0 ≤ t+r by grind)
  unfold continuous positive
  repeat split
  all_goals grind
end Reed.Curve
