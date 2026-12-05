import Polya.Replay.D2
import Polya.Replay.D3
import Polya.Replay.D4
import Polya.Replay.D5
import Polya.Replay.D6
import Polya.Replay.D7
import Polya.Replay.D8
import Polya.Replay.D9
import Polya.Replay.D10
import Polya.Primal.D2
import Polya.Primal.D3
import Polya.Primal.D4
import Polya.Primal.D5
import Polya.Primal.D6
import Polya.Primal.D7
import Polya.Primal.D8
import Polya.Primal.D9
import Polya.Primal.D10

noncomputable section
namespace Polya
open GramReplay Bernstein

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- All arithmetic refers to one model, one set of limits and the same
two-segment program. Attainment refers to the finite program. -/
structure ShellCertificate (n numerator : ℕ) (m : GramReplay.Model) (lim : Limits) (segs : List (ℕ×ℕ)) : Prop where
  dimension : lim.dimension=n
  count_pos : 0<lim.count
  segment_count : segs.length=2*lim.count
  global_test : ∃ f, global m f=(lim.globalCash,lim.globalError)
  global_budget : globalOK m.globalBasis.scale lim=true
  shells : ∀ i, i<lim.count+4 → Accepted m lim segs i
  coefficient : ∀ M tail, Shell.Feasible segs lim.charge lim.budget lim.capacityScale M tail →
    0<M → (numerator:ℝ)/10^8≤M^(-(2:ℝ)/n)
  attained : ∃ M tail, Shell.Feasible segs lim.charge lim.budget lim.capacityScale M tail ∧
    ∀ q t, Shell.Feasible segs lim.charge lim.budget lim.capacityScale q t → q≤M

theorem r2_dimension2 : ShellCertificate 2 72532285 Bernstein.D2.model Bernstein.D2.limits Shell.D2.segments := by
  refine ⟨rfl,by decide,by decide +kernel,⟨Bernstein.D2.globalFactors,Bernstein.D2.global_checked⟩,
    Bernstein.D2.global_accepted,Bernstein.D2.certificate,fun _ _=>Shell.D2.coefficient,?_⟩
  obtain ⟨t,att⟩ := Shell.D2.optimal_mass_attained
  exact ⟨_,t,att,fun _ _ state=>Shell.D2.mass_bound state⟩

theorem r2_dimension3 : ShellCertificate 3 78224749 Bernstein.D3.model Bernstein.D3.limits Shell.D3.segments := by
  refine ⟨rfl,by decide,by decide +kernel,⟨Bernstein.D3.globalFactors,Bernstein.D3.global_checked⟩,
    Bernstein.D3.global_accepted,Bernstein.D3.certificate,fun _ _=>Shell.D3.coefficient,?_⟩
  obtain ⟨t,att⟩ := Shell.D3.optimal_mass_attained
  exact ⟨_,t,att,fun _ _ state=>Shell.D3.mass_bound state⟩

theorem r2_dimension4 : ShellCertificate 4 82205650 Bernstein.D4.model Bernstein.D4.limits Shell.D4.segments := by
  refine ⟨rfl,by decide,by decide +kernel,⟨Bernstein.D4.globalFactors,Bernstein.D4.global_checked⟩,
    Bernstein.D4.global_accepted,Bernstein.D4.certificate,fun _ _=>Shell.D4.coefficient,?_⟩
  obtain ⟨t,att⟩ := Shell.D4.optimal_mass_attained
  exact ⟨_,t,att,fun _ _ state=>Shell.D4.mass_bound state⟩

theorem r2_dimension5 : ShellCertificate 5 85005389 Bernstein.D5.model Bernstein.D5.limits Shell.D5.segments := by
  refine ⟨rfl,by decide,by decide +kernel,⟨Bernstein.D5.globalFactors,Bernstein.D5.global_checked⟩,
    Bernstein.D5.global_accepted,Bernstein.D5.certificate,fun _ _=>Shell.D5.coefficient,?_⟩
  obtain ⟨t,att⟩ := Shell.D5.optimal_mass_attained
  exact ⟨_,t,att,fun _ _ state=>Shell.D5.mass_bound state⟩

theorem r2_dimension6 : ShellCertificate 6 87062891 Bernstein.D6.model Bernstein.D6.limits Shell.D6.segments := by
  refine ⟨rfl,by decide,by decide +kernel,⟨Bernstein.D6.globalFactors,Bernstein.D6.global_checked⟩,
    Bernstein.D6.global_accepted,Bernstein.D6.certificate,fun _ _=>Shell.D6.coefficient,?_⟩
  obtain ⟨t,att⟩ := Shell.D6.optimal_mass_attained
  exact ⟨_,t,att,fun _ _ state=>Shell.D6.mass_bound state⟩

theorem r2_dimension7 : ShellCertificate 7 88640800 Bernstein.D7.model Bernstein.D7.limits Shell.D7.segments := by
  refine ⟨rfl,by decide,by decide +kernel,⟨Bernstein.D7.globalFactors,Bernstein.D7.global_checked⟩,
    Bernstein.D7.global_accepted,Bernstein.D7.certificate,fun _ _=>Shell.D7.coefficient,?_⟩
  obtain ⟨t,att⟩ := Shell.D7.optimal_mass_attained
  exact ⟨_,t,att,fun _ _ state=>Shell.D7.mass_bound state⟩

theorem r2_dimension8 : ShellCertificate 8 89876011 Bernstein.D8.model Bernstein.D8.limits Shell.D8.segments := by
  refine ⟨rfl,by decide,by decide +kernel,⟨Bernstein.D8.globalFactors,Bernstein.D8.global_checked⟩,
    Bernstein.D8.global_accepted,Bernstein.D8.certificate,fun _ _=>Shell.D8.coefficient,?_⟩
  obtain ⟨t,att⟩ := Shell.D8.optimal_mass_attained
  exact ⟨_,t,att,fun _ _ state=>Shell.D8.mass_bound state⟩

theorem r2_dimension9 : ShellCertificate 9 90883525 Bernstein.D9.model Bernstein.D9.limits Shell.D9.segments := by
  refine ⟨rfl,by decide,by decide +kernel,⟨Bernstein.D9.globalFactors,Bernstein.D9.global_checked⟩,
    Bernstein.D9.global_accepted,Bernstein.D9.certificate,fun _ _=>Shell.D9.coefficient,?_⟩
  obtain ⟨t,att⟩ := Shell.D9.optimal_mass_attained
  exact ⟨_,t,att,fun _ _ state=>Shell.D9.mass_bound state⟩

theorem r2_dimension10 : ShellCertificate 10 91710296 Bernstein.D10.model Bernstein.D10.limits Shell.D10.segments := by
  refine ⟨rfl,by decide,by decide +kernel,⟨Bernstein.D10.globalFactors,Bernstein.D10.global_checked⟩,
    Bernstein.D10.global_accepted,Bernstein.D10.certificate,fun _ _=>Shell.D10.coefficient,?_⟩
  obtain ⟨t,att⟩ := Shell.D10.optimal_mass_attained
  exact ⟨_,t,att,fun _ _ state=>Shell.D10.mass_bound state⟩

end Polya
