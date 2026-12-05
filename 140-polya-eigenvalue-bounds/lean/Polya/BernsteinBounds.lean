import Polya.Bernstein
import Polya.R1Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

namespace Polya.Bernstein

def binVolumes (n : ℕ) (l u : ℚ) : Array ℚ :=
  let m := Polya.R1.moment n 0 l u
  let m1 := Polya.R1.moment n 1 l u
  let m2 := Polya.R1.moment n 2 l u
  let h := (u-l)^2
  #[(u^2*m-2*u*m1+m2)/h, 2*((l+u)*m1-l*u*m-m2)/h, (m2-2*l*m1+l^2*m)/h]

structure Limits where
  dimension : Nat
  count : Nat
  capacityScale : Nat
  charge : Nat
  budget : Nat
  globalCash : Int
  globalError : Int

private def certifiedGeometry (g : Geometry) (l r : ℚ) (inside : Bool) : Bool :=
  let want : Array (Array ℚ) := if inside then
    #[#[1,l,l^2],#[1,(l+r)/2,l*r],#[1,r,r^2]] else
    #[#[l^2,l,1],#[l*r,(l+r)/2,1],#[r^2,r,1]]
  g.scale > 0 && g.inside == inside &&
    (g.leftScaled:ℚ) == l*g.scale && (g.rightScaled:ℚ) == r*g.scale &&
    g.leftScaled % 2 == 0 && g.rightScaled % 2 == 0 && g.scale % 2 == 0 &&
    g.powers.map (fun v => v.map (fun (z : ℤ) => (z:ℚ))) ==
      want.map (fun v => v.map (fun (z : ℚ) => z*g.scale))

def globalOK (globalScale : ℕ) (lim : Limits) : Bool :=
  lim.charge > 0 && lim.capacityScale > 0 &&
    (lim.globalCash:ℚ)/((globalScale:ℚ)*den) ≤ (lim.budget:ℚ)/unit

/-- Exact checks for a shell's cash, both support slopes, breakpoint,
Bernstein integration weights, and the shared global and tail error budget. -/
def shellOK (globalScale localScale : ℕ) (lim : Limits) (k : ℕ) (g : Geometry) (res : LocalResult)
    (seg₁ seg₂ : ℕ × ℕ) : Bool :=
  let R : ℚ := if lim.dimension == 2 then 2 else 8/5
  let inside := k < lim.count
  let l := if inside then R*k/lim.count else ((k-lim.count:ℕ):ℚ)/(4*R)
  let r := if inside then R*(k+1)/lim.count else ((k-lim.count+1:ℕ):ℚ)/(4*R)
  let fac : ℚ := g.scale*(localScale:ℚ)*den
  let vol := binVolumes lim.dimension l r
  let b₁ : ℚ := seg₁.2 / lim.capacityScale
  let b₂ : ℚ := seg₂.2 / lim.capacityScale
  let d : ℚ := seg₁.1 / unit
  let e : ℚ := seg₂.1 / unit
  let eg : ℚ := lim.globalError / ((globalScale:ℚ)*den)
  let charge : ℚ := lim.charge / unit
  decide (k < lim.count+4) && certifiedGeometry g l r inside &&
    res.bounds.size == 3 && res.direct.size == 3 &&
    if inside then
      let cash := ((List.range 3).map (fun j => (res.bounds[j]!.1:ℚ)*vol[j]!/fac)).sum
      e ≤ d && b₁+b₂ == r^lim.dimension-l^lim.dimension &&
        res.direct.all (fun (z : ℤ) => (z:ℚ)/fac ≤ d) &&
        res.bounds.all (fun z => (z.2:ℚ)/fac ≤ e) &&
        (b₂ == 0 || cash ≤ (d-e)*b₁)
    else
      res.bounds.all (fun z => z.1 == 0 && (z.2:ℚ)/fac + eg ≤ 1-charge)

/-- The two linear bounds imply the two-segment shell envelope. -/
theorem shell_envelope {m v b c d e h : ℝ} (hm : m ≤ v)
    (hd : h ≤ d*m) (hc : h ≤ c+e*m) (hk : b=v ∨ c ≤ (d-e)*b) :
    h ≤ d*min m b + e*max 0 (m-b) := by
  by_cases hb : m ≤ b
  · rw [min_eq_left hb,max_eq_left (sub_nonpos.mpr hb)]
    simpa using hd
  · rw [min_eq_right (le_of_not_ge hb),max_eq_right (sub_nonneg.mpr (le_of_not_ge hb))]
    rcases hk with h | h
    · exact (hb (h ▸ hm)).elim
    · linarith

end Polya.Bernstein
