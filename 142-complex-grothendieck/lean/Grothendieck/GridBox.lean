import Grothendieck.BinEnclosures

namespace Grothendieck

/-- Endpoints in units of one fixed reciprocal integer. -/
structure GridBox where
  lower : ℤ
  upper : ℤ
  deriving DecidableEq

namespace GridBox

def Contains (v : GridBox) (grid : ℕ) (x : ℝ) : Prop :=
  (v.lower:ℝ)≤grid*x ∧ grid*x≤v.upper

def exactInt (grid : ℕ) (x : ℤ) : GridBox := ⟨grid*x,grid*x⟩
def add (v w : GridBox) : GridBox := ⟨v.lower+w.lower,v.upper+w.upper⟩
def sub (v w : GridBox) : GridBox := ⟨v.lower-w.upper,v.upper-w.lower⟩
def scale (p q : ℤ) (v : GridBox) : GridBox :=
  let lo := if 0≤p then v.lower else v.upper
  let hi := if 0≤p then v.upper else v.lower
  ⟨(p*lo)/q,-((-p*hi)/q)⟩

theorem exactInt_contains (g : ℕ) (z : ℤ) : (exactInt g z).Contains g (z:ℝ) := by
  simp [Contains,exactInt]

theorem add_contains {v w : GridBox} {g : ℕ} {x y : ℝ} (hx : v.Contains g x) (hy : w.Contains g y) :
    (v.add w).Contains g (x+y) := by
  simpa only [Contains,add,Int.cast_add,mul_add] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem sub_contains {v w : GridBox} {g : ℕ} {x y : ℝ} (hx : v.Contains g x) (hy : w.Contains g y) :
    (v.sub w).Contains g (x-y) := by
  simpa only [Contains,sub,Int.cast_sub,mul_sub] using And.intro (sub_le_sub hx.1 hy.2) (sub_le_sub hx.2 hy.1)

private theorem round_lower (z q : ℤ) (hq : 0<q) : (z/q)*q≤z := by
  have hh := Int.emod_nonneg z hq.ne'
  have he := Int.emod_add_mul_ediv z q
  rw [mul_comm q] at he
  omega

theorem scale_contains {v : GridBox} {g : ℕ} {x : ℝ} (hx : v.Contains g x)
    (p q : ℤ) (hq : 0<q) : (scale p q v).Contains g ((p:ℝ)/q*x) := by
  let a := if 0≤p then v.lower else v.upper
  let b := if 0≤p then v.upper else v.lower
  have h (z : ℤ) : ((z/q:ℤ):ℝ)*q≤(z:ℝ) := by exact_mod_cast round_lower z q hq
  have hs : (p:ℝ)*a≤p*((g:ℝ)*x) ∧ (p:ℝ)*((g:ℝ)*x)≤p*b := by
    by_cases hp : 0≤p
    · simp only [a,b,hp,ite_true]
      exact ⟨mul_le_mul_of_nonneg_left hx.1 (by exact_mod_cast hp),
        mul_le_mul_of_nonneg_left hx.2 (by exact_mod_cast hp)⟩
    · simp only [a,b,hp,ite_false]
      have hp' : (p:ℝ)≤0 := by exact_mod_cast (le_of_not_ge hp)
      exact ⟨mul_le_mul_of_nonpos_left hx.2 hp',mul_le_mul_of_nonpos_left hx.1 hp'⟩
  have hl := h (p*a)
  have hu := h (-(p*b))
  push_cast at hl hu
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  change (((p*a)/q:ℤ):ℝ)≤_ ∧ _≤((-((-p*b)/q):ℤ):ℝ)
  rw [show (g:ℝ)*((p:ℝ)/q*x)=((p:ℝ)*(g*x))/q by ring,le_div_iff₀ hq',div_le_iff₀ hq',Int.cast_neg,neg_mul]
  constructor
  · exact hl.trans hs.1
  · rw [← neg_mul] at hu
    exact hs.2.trans (by linarith)

def mulRat (a : ℚ) (v : GridBox) : GridBox := scale a.num a.den v

theorem mulRat_contains (a : ℚ) {v : GridBox} {g : ℕ} {x : ℝ} (h : v.Contains g x) :
    (mulRat a v).Contains g ((a:ℝ)*x) := by
  have hh := scale_contains h a.num a.den (by exact_mod_cast a.den_pos)
  simpa only [mulRat,Rat.cast_def,Int.cast_natCast] using hh

end GridBox
end Grothendieck
