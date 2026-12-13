module

public import HerzogSchonheim.SimplePrices
public import HerzogSchonheim.A6

/-! # Weighted comparisons along an arbitrary finite tower of the checked factors -/

@[expose] public section
namespace HerzogSchonheim
open Exponents
universe u v

/-- Closure under extensions. The second coordinate change permits the
additional simple factor of order 168. -/
inductive SmallSeries (both : Bool) : (G : Type u) → [Group G] → Prop
  | solvable (G : Type u) [Group G] [Group.IsSolvable G] : SmallSeries both G
  | sixty (G : Type u) [Group G] [IsSimpleGroup G] (h : Nat.card G = 60) : SmallSeries both G
  | threeSixty (G : Type u) [Group G] [IsSimpleGroup G] (h : Nat.card G = 360)
      (ho : Clean G) : SmallSeries both G
  | binary (G : Type u) [Group G] [IsSimpleGroup G] (h : Nat.card G = 168)
      (hb : both = true) : SmallSeries both G
  | extension {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
      (lower : SmallSeries both N) (upper : SmallSeries both (G ⧸ N)) : SmallSeries both G

theorem SmallSeries.bound {G : Type u} [Group G] {both : Bool} (h : SmallSeries both G)
    [ft : Fintype G] {n : ℕ} (hn : 0 < n) (hd : Nat.card G ∣ n)
    (h10 : 10 ∣ n) (h7 : both = true → 70 ∣ n) :
    Exponents.Comparison.{u,v} (if both then psi n else theta n) (fun _ : Subgroup G => 1) := by
  have hc : Scheme (if both then psi n else theta n) n := by
    split
    · exact (psi_scheme hn (h7 (by assumption))).1
    exact (theta_scheme hn h10).1
  induction h generalizing ft with
  | solvable A => intro I; exact solvable_comparison (hc.of_dvd hd)
  | sixty A he =>
    intro I
    rw [he] at hd
    split
    · exact simple60_psi he hn hd (h7 (by assumption))
    exact simple60_theta he hn hd
  | threeSixty A he ho =>
    intro I
    rw [he] at hd
    split
    · exact simple360_psi he ho hn hd (h7 (by assumption))
    exact simple360_theta he ho hn hd
  | binary A he hb =>
    intro I
    rw [he] at hd
    rw [ite_eq_left hb]
    exact simple168_psi he hn hd (h7 hb)
  | @extension A _ N hN _ _ ihi ihq =>
    let := Fintype.ofFinite N
    let := Fintype.ofFinite (A ⧸ N)
    let c := if both then psi n else theta n
    have hu : Exponents.Comparison.{u,v} c (fun _ : Subgroup N => 1) :=
      ihi (N.card_subgroup_dvd_card.trans hd)
    have hv : Exponents.Comparison.{u,v} c (fun _ : Subgroup (A ⧸ N) => 1) :=
      ihq (N.index_dvd_card.trans hd)
    have hw : Exponents.Comparison.{u,v} c (fun _ : Subgroup A => 1*1) :=
      Exponents.Comparison.series_step (fun _ => zero_le_one) (fun _ => zero_le_one) (hc.of_dvd hd) hu hv
    simp only [one_mul] at hw
    exact @hw

end HerzogSchonheim
