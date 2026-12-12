module

public import Track175.Data.Bank00
public import Track175.Data.Bank01
public import Track175.Data.Bank02
public import Track175.Data.Bank03
public import Track175.Data.Bank04
public import Track175.Data.Bank05
public import Track175.Data.Bank06
public import Track175.Data.Bank07
public import Track175.Data.Bank08
public import Track175.Data.Bank09
public import Track175.Data.Bank10
public import Track175.Data.Bank11
public import Track175.Data.Bank12
public import Track175.Data.Bank13

@[expose] public section

noncomputable section
namespace Track175.Record

def assembled : Block := combineAll [
  Data.Bank00,
  Data.Bank01,
  Data.Bank02,
  Data.Bank03,
  Data.Bank04,
  Data.Bank05,
  Data.Bank06,
  Data.Bank07,
  Data.Bank08,
  Data.Bank09,
  Data.Bank10,
  Data.Bank11,
  Data.Bank12,
  Data.Bank13]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem assembled_totals :
    assembled.s = ⟨true, 948623684860, -38777820464, -45687400404, 1846009902⟩ := by decide +kernel

end Track175.Record
