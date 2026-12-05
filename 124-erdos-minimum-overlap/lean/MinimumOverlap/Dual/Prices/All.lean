import MinimumOverlap.Dual.Prices.Block0
import MinimumOverlap.Dual.Prices.Block1
import MinimumOverlap.Dual.Prices.Block2
import MinimumOverlap.Dual.Prices.Block3
import MinimumOverlap.Dual.Prices.Block4
import MinimumOverlap.Dual.Prices.Block5
import MinimumOverlap.Dual.Prices.Block6
import MinimumOverlap.Dual.Prices.Block7
import MinimumOverlap.Dual.Prices.Block8

namespace MinimumOverlap.Certificate.Dual.R2

private theorem each_price (rows : List Strip) (h : rows.foldr (fun r p => goodPrice r ∧ p) True) :
    ∀ r ∈ rows, goodPrice r := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    intro t ht; rcases List.mem_cons.mp ht with rfl | ht
    · exact h.1
    · exact ih h.2 t ht

theorem all_prices : ∀ r ∈ MinimumOverlap.Certificate.R2.central, goodPrice r :=
  each_price _ ⟨good0, good1, good2, good3, good4, good5, good6, good7, good8, good9, good10, good11, good12, good13, good14, good15, good16, good17, good18, good19, good20, good21, good22, good23, good24, good25, good26, good27, good28, good29, good30, good31, good32, good33, good34, good35, good36, good37, good38, good39, good40, good41, good42, good43, good44, good45, good46, good47, good48, good49, good50, good51, good52, good53, good54, good55, good56, good57, good58, good59, good60, good61, good62, good63, good64, good65, good66, good67, good68, good69, trivial⟩

end MinimumOverlap.Certificate.Dual.R2
