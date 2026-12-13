module

public import HerzogSchonheim.SevenStabilizer
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! # Transporting a matching between two blocks around ordered triples -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical
variable {G X : Type*} [Group G] [MulAction G X]

theorem transitive_triples (h : IsMultiplyPretransitive G X 3) {a b c i j k : X}
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c)
    (h4 : i ≠ j) (h5 : i ≠ k) (h6 : j ≠ k) :
    ∃ g : G, g • a = i ∧ g • b = j ∧ g • c = k := by
  let e (x y z : X) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Fin 3 ↪ X :=
    ⟨![x,y,z], by
      intro u v he
      fin_cases u <;> fin_cases v <;> simp_all⟩
  obtain ⟨g,hg⟩ := (isMultiplyPretransitive_iff).mp h (e a b c h1 h2 h3) (e i j k h4 h5 h6)
  exact ⟨g,congrArg (fun f : Fin 3 ↪ X => f 0) hg,congrArg (fun f : Fin 3 ↪ X => f 1) hg,
    congrArg (fun f : Fin 3 ↪ X => f 2) hg⟩

private theorem matching_constant [Finite X] (hcard : 3 ≤ Nat.card X)
    (h3 : IsMultiplyPretransitive G X 3) (v : G → X → ZMod 2) (w : X → X → ZMod 2)
    (hw : ∀ g : G, ∀ {x y}, x ≠ y → w (g • x) (g • y) = w x y + v g x - v g y)
    (a b : X) (hab : a ≠ b) :
    ∃ f : X → ZMod 2, ∀ g : G, ∀ x : X,
      v g x + f x - f (g • x) = v g a + f a - f (g • a) := by
  obtain ⟨c,hc⟩ : ∃ c : X, c ∉ ({a,b} : Set X) := by
    by_contra! h
    have := congrArg Set.ncard (Set.eq_univ_of_forall h)
    rw [Set.ncard_univ,Set.ncard_pair hab] at this
    omega
  simp at hc
  let K := w a b + w b c - w a c
  have ht (x y z : X) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
      w x y + w y z - w x z = K := by
    obtain ⟨g,rfl,rfl,rfl⟩ := transitive_triples h3 hab (Ne.symm hc.1) (Ne.symm hc.2) hxy hxz hyz
    rw [hw g hab,hw g (Ne.symm hc.2),hw g (Ne.symm hc.1)]
    unfold K
    abel
  have hs (x : X) (hx : x ≠ a) : w x a + w a x = K + K := by
    obtain ⟨y,hy⟩ : ∃ y : X, y ∉ ({a,x} : Set X) := by
      by_contra! h
      have := congrArg Set.ncard (Set.eq_univ_of_forall h)
      rw [Set.ncard_univ,Set.ncard_pair hx.symm] at this
      omega
    simp at hy
    conv_rhs => lhs;rw [← ht x a y hx (Ne.symm hy.2) (Ne.symm hy.1)]
    conv_rhs => rhs;rw [← ht a x y hx.symm (Ne.symm hy.1) (Ne.symm hy.2)]
    abel
  let f (x : X) := if x = a then 0 else w x a - K
  have hf (x y : X) (hxy : x ≠ y) : w x y = f x - f y + K := by
    by_cases hx : x = a
    · subst x
      simp only [f,ite_true,ite_eq_right hxy.symm]
      conv_rhs => rhs;rw [show K = (w y a + w a y) - K by rw [hs y hxy.symm];abel]
      abel
    by_cases hy : y = a
    · subst y
      simp only [f,ite_eq_right hx,ite_true]
      abel
    simp only [f,ite_eq_right hx,ite_eq_right hy]
    exact sub_eq_iff_eq_add.mp (show w x y - (w x a - K - (w y a - K)) = K by
      rw [← ht x y a hxy hx hy];abel) |>.trans (add_comm _ _)
  refine ⟨f,fun g x => ?_⟩
  by_cases hx : x = a
  · rw [hx]
  have hu := hw g hx
  rw [hf _ _ ((MulAction.injective g).ne hx),hf _ _ hx] at hu
  calc
    _ = (f x - f a + K + v g x - v g a) - (f (g • x) - f (g • a) + K) +
        (v g a + f a - f (g • a)) := by abel
    _ = _ := by rw [← hu];abel

theorem matching [Finite X] (hcard : 3 ≤ Nat.card X) (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (h2 : IsMultiplyPretransitive G X 2) (h3 : IsMultiplyPretransitive G X 3)
    (v : G → X → ZMod 2) (hv : ∀ g h : G, ∀ x, v (g*h) x = v g (h • x) + v h x)
    {a b : X} (hab : a ≠ b) (he : ∀ g : G, g • a = a → g • b = b → v g a = v g b)
    {u : G} (hu : u • a = a) (hu' : v u a ≠ 0) : False := by
  have ht (x y : X) : ∃ g : G, x ≠ y → g • a = x ∧ g • b = y := by
    by_cases h : x = y
    · exact ⟨1,fun e => False.elim (e h)⟩
    obtain ⟨g,hg⟩ := (is_two_pretransitive_iff).mp h2 hab h
    exact ⟨g,fun _ => hg⟩
  choose r hr using ht
  let w (x y : X) := v (r x y) a - v (r x y) b
  have hw (g : G) {x y : X} (h : x ≠ y) :
      w (g • x) (g • y) = w x y + v g x - v g y := by
    let l := r (g • x) (g • y)
    let k := r x y
    obtain ⟨ha,hb⟩ := hr x y h
    obtain ⟨ha',hb'⟩ := hr _ _ ((MulAction.injective g).ne h)
    let z := l⁻¹ * (g*k)
    have hza : z • a = a := by
      unfold z l k
      rw [mul_smul,mul_smul,ha]
      exact inv_smul_eq_iff.mpr ha'.symm
    have hzb : z • b = b := by
      unfold z l k
      rw [mul_smul,mul_smul,hb]
      exact inv_smul_eq_iff.mpr hb'.symm
    have hl : l*z = g*k := mul_inv_cancel_left _ _
    change v l a - v l b = v k a - v k b + v g x - v g y
    calc
      _ = v (l*z) a - v (l*z) b := by rw [hv l z a,hv l z b,hza,hzb,he _ hza hzb];abel
      _ = _ := by rw [hl,hv g k a,hv g k b,show k • a = x from ha,show k • b = y from hb];abel
  obtain ⟨f,hf⟩ := matching_constant hcard h3 v w hw a b hab
  let F : G →* Multiplicative (ZMod 2) := {
    toFun g := Multiplicative.ofAdd (v g a + f a - f (g • a))
    map_one' := by
      have hh := hv 1 1 a
      simp at hh
      simp [hh]
    map_mul' g h := by
      apply Multiplicative.toAdd.injective
      change v (g*h) a + f a - f ((g*h) • a) = v g a + f a - f (g • a) + (v h a + f a - f (h • a))
      rw [hv,mul_smul,← hf g (h • a)]
      abel }
  have hn : F.ker ≠ ⊤ := by
    intro ht
    have hh := MonoidHom.mem_ker.mp (show u ∈ F.ker by rw [ht];trivial)
    change Multiplicative.ofAdd (v u a + f a - f (u • a)) = 1 at hh
    simp [hu] at hh
    exact hu' hh
  have hl := hG _ hn
  rw [index_ker] at hl
  have hh := Nat.card_le_card_of_injective _ F.range.subtype_injective
  rw [show Nat.card (Multiplicative (ZMod 2)) = 2 from Nat.card_congr Multiplicative.toAdd
    |>.trans (by simp)] at hh
  omega

end HerzogSchonheim
