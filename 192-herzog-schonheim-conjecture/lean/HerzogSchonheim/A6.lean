module

public import HerzogSchonheim.List360
public import HerzogSchonheim.SixCycles
public import HerzogSchonheim.Arithmetic360

/-! # The two weighted comparisons for the alternating group on six letters -/

public section
namespace HerzogSchonheim.Exponents
universe u v
variable {G : Type u} [Group G] [Fintype G] [IsSimpleGroup G] {n : ℕ}

theorem simple360_theta (hg : Nat.card G = 360) (h : Clean G) (hn : 0 < n) (hd : 360 ∣ n) :
    Comparison.{u,v} (theta n) (fun _ : Subgroup G => 1) :=
  comparison360 hg ((theta_scheme hn ((by decide : 10 ∣ 360).trans hd)).1.of_dvd
    (by rwa [hg])) h.noHalf (links_theta n) (simple360_list hg h)

theorem simple360_psi (hg : Nat.card G = 360) (h : Clean G) (hn : 0 < n) (hd : 360 ∣ n)
    (h7 : 70 ∣ n) : Comparison.{u,v} (psi n) (fun _ : Subgroup G => 1) :=
  comparison360 hg ((psi_scheme hn h7).1.of_dvd (by rwa [hg]))
    h.noHalf (links_psi n) (simple360_list hg h)

theorem alternatingSix_theta (hn : 0 < n) (hd : 360 ∣ n) :
    Comparison.{0,v} (theta n) (fun _ : Subgroup (alternatingGroup (Fin 6)) => 1) := by
  have : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
  intro I
  exact simple360_theta six_card six_orders hn hd

theorem alternatingSix_psi (hn : 0 < n) (hd : 360 ∣ n) (h7 : 70 ∣ n) :
    Comparison.{0,v} (psi n) (fun _ : Subgroup (alternatingGroup (Fin 6)) => 1) := by
  have : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
  intro I
  exact simple360_psi six_card six_orders hn hd h7

end HerzogSchonheim.Exponents
