import DiffBases.DomainLocation
import DiffBases.InputSoundness
import DiffBases.LineReplayDomains
import DiffBases.DiameterReplayDomains1
import DiffBases.DiameterReplayDomains2
import DiffBases.DiameterReplayDomains3

namespace DiffBases.Certificate

theorem line_replay_domains : (lineBranches.all (fun c ↦ rootDomain c.1 c.2)) = true := by
  simp only [lineBranches,List.all_cons,List.all_nil,
    line00_domain, line01_domain, line02_domain, line03_domain, line04_domain,
    line05_domain, line06_domain, line07_domain, line08_domain, line09_domain,
    line10_domain, line11_domain, line12_domain, line13_domain, line14_domain,
    line15_domain, line16_domain, line17_domain, line18_domain, line19_domain,
    line20_domain, line21_domain, line22_domain, line23_domain, line24_domain,
    line25_domain, line26_domain, line27_domain, line28_domain, line29_domain,
    line30_domain, line31_domain, line32_domain, line33_domain, line34_domain,
    line35_domain, line36_domain, line37_domain, line38_domain, line39_domain,
    line40_domain, line41_domain, line42_domain, line43_domain, line44_domain,
    line45_domain, line46_domain, line47_domain, line48_domain, line49_domain,
    Bool.and_self]

theorem line_witness_at (j : Fin 50) {p x : ℝ}
    (hlo : decode (lineEntry j).1.seedLow ≤ p) (hhi : p ≤ decode (lineEntry j).1.upper)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hmass : p ≤ decode (arc (lineEntry j).1 (lineEntry j).1.radius)*(1-x))
    (hvar : 2*p^2*(decode (lineEntry j).1.radius)^2*x ≤ decode (moment (lineEntry j).1 (lineEntry j).1.radius)) :
    ∃ (q : Box) (w : Witness), q.Contains (p*unit) (x*unit) ∧ accepted (lineEntry j).1 q w = true ∧
      witnessDomain (lineEntry j).1 q w = true := by
  have hm : lineEntry j ∈ lineBranches := List.getElem_mem ..
  exact replay_locates_witness_in_domain (List.all_eq_true.mp line_cover_replay _ hm)
    (List.all_eq_true.mp line_replay_domains _ hm) (List.all_eq_true.mp line_guards _ hm) hlo hhi hx hx1 hmass hvar

theorem diameter_replay_domains : (diameterBranches.all (fun c ↦ rootDomain c.1 c.2)) = true := by
  simp only [diameterBranches,List.all_cons,List.all_nil,
    diameter00_domain, diameter01_domain, diameter02_domain, diameter03_domain, diameter04_domain,
    diameter05_domain, diameter06_domain, diameter07_domain, diameter08_domain, diameter09_domain,
    diameter10_domain, diameter11_domain, diameter12_domain, diameter13_domain, diameter14_domain,
    diameter15_domain, diameter16_domain, diameter17_domain, diameter18_domain, diameter19_domain,
    diameter20_domain, diameter21_domain, diameter22_domain, diameter23_domain, diameter24_domain,
    diameter25_domain, diameter26_domain, diameter27_domain, diameter28_domain, diameter29_domain,
    diameter30_domain, diameter31_domain, diameter32_domain, diameter33_domain, diameter34_domain,
    diameter35_domain, diameter36_domain, diameter37_domain, diameter38_domain, diameter39_domain,
    diameter40_domain, diameter41_domain, diameter42_domain, diameter43_domain, diameter44_domain,
    diameter45_domain, diameter46_domain, diameter47_domain, diameter48_domain, diameter49_domain,
    Bool.and_self]

theorem diameter_witness_at (j : Fin 50) {p x : ℝ}
    (hlo : decode (diameterEntry j).1.seedLow ≤ p) (hhi : p ≤ decode (diameterEntry j).1.upper)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hmass : p ≤ decode (arc (diameterEntry j).1 (diameterEntry j).1.radius)*(1-x))
    (hvar : 2*p^2*(decode (diameterEntry j).1.radius)^2*x ≤ decode (moment (diameterEntry j).1 (diameterEntry j).1.radius)) :
    ∃ (q : Box) (w : Witness), q.Contains (p*unit) (x*unit) ∧ accepted (diameterEntry j).1 q w = true ∧
      witnessDomain (diameterEntry j).1 q w = true := by
  have hm : diameterEntry j ∈ diameterBranches := List.getElem_mem ..
  exact replay_locates_witness_in_domain (List.all_eq_true.mp diameter_cover_replay _ hm)
    (List.all_eq_true.mp diameter_replay_domains _ hm) (List.all_eq_true.mp diameter_guards _ hm) hlo hhi hx hx1 hmass hvar

end DiffBases.Certificate
