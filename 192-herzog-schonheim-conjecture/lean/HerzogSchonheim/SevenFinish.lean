module

public import HerzogSchonheim.MiddleGlobal
public import HerzogSchonheim.SevenBounds1
public import HerzogSchonheim.SevenBounds2
public import HerzogSchonheim.SevenBounds3
public import HerzogSchonheim.SevenBounds4
public import HerzogSchonheim.SevenBounds5
public import HerzogSchonheim.SevenBounds6
public import HerzogSchonheim.SevenBounds7
public import HerzogSchonheim.SevenBounds8
public import HerzogSchonheim.SevenBounds9

/-! # Completion of the weighted comparison on the seven-letter group -/

public section
namespace HerzogSchonheim.Exponents
open Alt7 Alt7.Costs
universe u v

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem incidence_price : IncidencePrice := by
  have he : Alt7.incidence = [
    ([20,21,24,36],75),
    ([12,18,20,21],55),
    ([10,21,24,36],69),
    ([10,18,21,24],57),
    ([10,12,18,21],45),
    ([9,12,20,21],49),
    ([8,12,18,21],43),
    ([8,10,12,18],34),
    ([8,10,12,18,21],49),
    ([8,9,12,21],37),
    ([8,9,10,12],28),
    ([8,9,10,12,21],43),
    ([7,20,24,36],65),
    ([7,12,18,20],45),
    ([7,10,24,36],59),
    ([7,10,18,24],47),
    ([7,10,12,18],35),
    ([7,9,12,20],39),
    ([7,8,12,18],33),
    ([7,8,10,36],51),
    ([7,8,10,18],35),
    ([7,8,10,12],27),
    ([7,8,10,12,18],39),
    ([7,8,9,12],27),
    ([7,8,9,10,12],33),
    ([6,7,8,10],23),
    ([6,7,8,9,10],29),
    ([5,8,12,18,21],45),
    ([5,8,9,12,21],39),
    ([5,7,8,12,18],35),
    ([5,7,8,9,12],29),
    ([5,6,7,8,9],25),
    ([4,5,6,7,9],21)] := by decide +kernel
  intro z hz
  rw [he] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact coversRow20x21x24x36
  · exact coversRow12x18x20x21
  · exact coversRow10x21x24x36
  · exact coversRow10x18x21x24
  · exact coversRow10x12x18x21
  · exact coversRow9x12x20x21
  · exact coversRow8x12x18x21
  · exact coversRow8x10x12x18
  · exact coversRow8x10x12x18x21
  · exact coversRow8x9x12x21
  · exact coversRow8x9x10x12
  · exact coversRow8x9x10x12x21
  · exact coversRow7x20x24x36
  · exact coversRow7x12x18x20
  · exact coversRow7x10x24x36
  · exact coversRow7x10x18x24
  · exact coversRow7x10x12x18
  · exact coversRow7x9x12x20
  · exact coversRow7x8x12x18
  · exact coversRow7x8x10x36
  · exact coversRow7x8x10x18
  · exact coversRow7x8x10x12
  · exact coversRow7x8x10x12x18
  · exact coversRow7x8x9x12
  · exact coversRow7x8x9x10x12
  · exact coversRow6x7x8x10
  · exact coversRow6x7x8x9x10
  · exact coversRow5x8x12x18x21
  · exact coversRow5x8x9x12x21
  · exact coversRow5x7x8x12x18
  · exact coversRow5x7x8x9x12
  · exact coversRow5x6x7x8x9
  · exact coversRow4x5x6x7x9

theorem remaining_cases : RemainingCases.{u,v} :=
  remaining_of_incidence incidence_price

end HerzogSchonheim.Exponents
