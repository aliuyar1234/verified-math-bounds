module

public import FEI.General
public import FEI.Forest

/-! The second comparison row, kept separate from the C + 17/8 transfer. -/
@[expose] public section
noncomputable section
namespace FEI
open Cube Real Set
open scoped Classical
variable {a : Cube}

structure AuxRow (u v A : ℝ → ℝ) : Prop where
  cu : ContinuousOn u interval
  cv : ContinuousOn v interval
  pos : ∀ t ∈ interiorTime, 0 < A t
  step : ∀ t ∈ interiorTime, ∃ du dv, HasDerivWithinAt u du (Iio t) t ∧
    HasDerivWithinAt v dv (Iio t) t ∧ drift t ≤ du ∧
    κ (A t) + max (drift t + 1 + log (A t) + v t - u t) 0 ≤ dv

private theorem aux_algebra {F δ z r u v du dv B k l L : ℝ}
    (hδ : 0 ≤ δ) (hz : 0 ≤ z) (hr : 0 ≤ r)
    (hu : B ≤ du) (hv : k + max (B+1+l+v-u) 0 ≤ dv)
    (hL : L ≤ F + k*r + (1+l+k)*z + B*(δ+z)) :
    L - du*δ - u*(δ+z) - dv*(r+z) - v*r ≤ F - u*δ - v*(r+z) := by
  have he := (add_le_add le_rfl (le_max_left _ _)).trans hv
  have he' := (add_le_add le_rfl (le_max_right _ _)).trans hv
  linarith only [hL,mul_le_mul_of_nonneg_right hu hδ,mul_le_mul_of_nonneg_right he hz,
    mul_le_mul_of_nonneg_right he' hr]

theorem compare_aux {p : ℝ → Law a} {f : Fn a} {u v A : ℝ → ℝ}
    (hf : Boolean f) (hm : Motion p f) (hs : AuxRow u v A)
    (h₀ : ∀ r, Fpath p f r 0 ≤ u 0 * Dpath p f r 0 + v 0 * Vpath p f r 0) :
    ∀ r t, t ∈ interval → Fpath p f r t ≤ u t * Dpath p f r t + v t * Vpath p f r t := by
  let Y := fun r t => Fpath p f r t - (u t * Dpath p f r t + v t * Vpath p f r t)
  suffices hh : ∀ r t, t ∈ interval → Y r t ≤ 0 from fun r t h => sub_nonpos.mp (hh r t h)
  apply restriction_comparison (a := a) Y (fun r => sub_nonpos.mpr (h₀ r))
    (fun r => (hm.cf r).sub ((hs.cu.mul (hm.cd r)).add (hs.cv.mul (hm.cv r))))
  intro r t ht hY ih
  obtain ⟨L⟩ := hm.loss r t ht
  obtain ⟨du,dv,hdu,hdv,hu,hv⟩ := hs.step t ht
  refine ⟨_, L.hF.sub ((hdu.mul L.hD).add (hdv.mul L.hV)), ?_⟩
  have hj := L.jump.pos (fun s => Y s t) hY ih
  have hj' : 0 ≤ L.jump.op (fun s => Fpath p f s t) -
      (u t * L.jump.op (fun s => Dpath p f s t) +
       v t * L.jump.op (fun s => Vpath p f s t)) := by
    change 0 ≤ L.jump.op ((fun s => Fpath p f s t) -
      (u t • (fun s => Dpath p f s t) + v t • (fun s => Vpath p f s t))) at hj
    simpa only [map_sub,map_add,map_smul,smul_eq_mul] using hj
  have hfr := hf.restrict r
  have hc := pair_entropy (p t) hfr (hs.pos t ht)
  have hL := L.entropy.trans (add_le_add_left hc _)
  have hW := weight_bounds (p t) hfr
  have hb := aux_algebra (δ := Dpath p f r t) (F := Fpath p f r t)
    (delta_nonneg (p t) hfr) hW.2.1 hW.1 hu hv hL
  have he : R (p t) (restrict f r) + W (p t) (restrict f r) = Vpath p f r t := by
    rw [W,Vpath]; ring
  rw [he] at hb
  unfold Y
  linarith only [hb,hj',congrArg (fun x => u t * x) L.deficit,
    congrArg (fun x => v t * x) L.variance]

def regularK (t : ℝ) :=
  let x := timeFrac t
  (15/2 + 11*x/10 + 3/20*(1 - (1-x)^5))*log 2

def regularGamma (t : ℝ) :=
  let x := timeFrac t
  1/((46/25 + 2*x - x^2 + x^3/2)^2-1)


def auxD (t : ℝ) :=
  let x := timeFrac t
  log (480/11) + log 2*(2*x+(2*x-x^2)/9)
def auxV (t : ℝ) :=
  let x := timeFrac t
  log (40/9) + log 2*(4*x/5-9*x^2/40)
def auxA (t : ℝ) :=
  let x := timeFrac t
  2/5+(x+x^2)/2

def regularW (t : ℝ) :=
  ((regularK t - auxD t) / auxV t - regularGamma t) / (1 + regularGamma t)

theorem regular_pos {t : ℝ} (ht : t ∈ interiorTime) :
    0 < auxV t ∧ 0 < 1 + regularGamma t := by
  have hl : 0 ≤ timeFrac t := div_nonneg ht.1.le log2pos.le
  have hu : timeFrac t ≤ 1 := (div_le_one log2pos).mpr ht.2
  constructor
  · have hh : 0 ≤ 4*timeFrac t/5 - 9*timeFrac t^2/40 := by nlinarith
    exact add_pos_of_pos_of_nonneg (log_pos (by norm_num)) (mul_nonneg log2pos.le hh)
  · have hh : 1 < 46/25 + 2*timeFrac t - timeFrac t^2 + timeFrac t^3/2 := by
      nlinarith [show 0 ≤ timeFrac t^3 by positivity]
    unfold regularGamma
    exact add_pos zero_lt_one (div_pos zero_lt_one (by nlinarith))

theorem regular_of_motion {A : ℝ → ℝ} {p : ℝ → Law a} {f : Fn a}
    (hf : Boolean f) (hm : Motion p f)
    (hfair : FairRestrictions (15/2) f)
    (haux : ∀ r, nats (fair a) (restrict f r) ≤
      log (480/11) * Delta (fair a) (restrict f r) + log (40/9) * V (fair a) (restrict f r))
    (hs : ScalarRow regularK regularGamma A regularW)
    (ha : AuxRow auxD auxV auxA)
    (hp : Pivot p f regularK regularGamma) :
    Hplus (p (log 2)) f ≤ (35/4) * Delta (p (log 2)) f := by
  have h₀ (r : Pins a) : Fpath p f r 0 ≤ regularK 0 * Dpath p f r 0 := by
    have hh : regularK 0 = (15/2) * log 2 := by norm_num [regularK,timeFrac]
    rw [Fpath,nats,Dpath,hm.start,hh,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hfair r) log2pos.le
  have h₁ (r : Pins a) : Fpath p f r 0 ≤ auxD 0 * Dpath p f r 0 + auxV 0 * Vpath p f r 0 := by
    simpa [Fpath,Dpath,Vpath,hm.start,auxD,auxV,timeFrac] using haux r
  have he := compare_aux hf hm ha h₁
  have hw (r : Pins a) (t : ℝ) (ht : t ∈ interiorTime)
      (hgt : regularK t * Dpath p f r t < Fpath p f r t)
      (hr : R (p t) (restrict f r) ≤ regularGamma t * (Dpath p f r t + W (p t) (restrict f r))) :
      regularW t * Dpath p f r t ≤ W (p t) (restrict f r) := by
    obtain ⟨hv,hg⟩ := regular_pos ht
    have hx := he r t ⟨ht.1.le,ht.2⟩
    have hz : Vpath p f r t = R (p t) (restrict f r) + W (p t) (restrict f r) := by
      rw [Vpath,W]; ring
    rw [hz] at hx
    unfold regularW
    rw [div_mul_eq_mul_div,div_le_iff₀ hg,sub_mul,div_mul_eq_mul_div,
      sub_le_iff_le_add,div_le_iff₀ hv]
    linarith only [hx,hgt,mul_le_mul_of_nonneg_left hr hv.le]
  have H := compare_row hf hm hs hp h₀ hw (noPins a) (log 2) ⟨log2pos.le,le_rfl⟩
  rw [Fpath,nats,Dpath,restrict_none,regularK,timeFrac,div_self log2pos.ne'] at H
  apply le_of_mul_le_mul_right _ log2pos
  linarith only [H]

end FEI
