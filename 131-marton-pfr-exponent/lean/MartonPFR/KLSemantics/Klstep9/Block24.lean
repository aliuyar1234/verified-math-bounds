import MartonPFR.KLSemantics.Klstep9.Data

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry221 : CheckedKLRow := ⟨221, 1, (.shannon ⟨#[527,31], #[528,496], #[528], #[527,495,31], #[[0,1]], #[[0]], #[[0],[1],[1]], #[[],[1],[]]⟩ d2018 d2019 d2020 d2021)⟩
theorem checked221 : entry221.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
