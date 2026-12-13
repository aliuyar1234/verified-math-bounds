module

public import HerzogSchonheim.SevenCoverage
public import HerzogSchonheim.SevenLines
public import HerzogSchonheim.SevenBook21
public import HerzogSchonheim.SevenBook9
public import HerzogSchonheim.SevenBook8
public import HerzogSchonheim.SevenBook5
public import HerzogSchonheim.SevenBook6
public import HerzogSchonheim.SevenBook4
public import HerzogSchonheim.SevenBook10
public import HerzogSchonheim.SevenBook18
public import HerzogSchonheim.SevenBook12
public import HerzogSchonheim.SevenBook7
public import HerzogSchonheim.SevenBook36
public import HerzogSchonheim.SevenBook24

/-! # The tables contain every subgroup at the specified orders -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

theorem covers21 : book21.Covers 21 :=
  Book.covers represents21 rfl anchor21 rot21five rot21seven direct21

theorem covers9 : book9.Covers 9 :=
  Book.covers represents9 rfl anchor9 rot9five rot9seven direct9

theorem covers8 : book8.Covers 8 :=
  Book.covers represents8 rfl anchor8 rot8five rot8seven direct8

theorem covers5 : book5.Covers 5 :=
  Book.covers represents5 rfl anchor5 rot5five rot5seven direct5

theorem covers6 : book6.Covers 6 :=
  Book.covers represents6 rfl anchor6 rot6five rot6seven direct6

theorem covers4 : book4.Covers 4 :=
  Book.covers represents4 rfl anchor4 rot4five rot4seven direct4

theorem covers10 : book10.Covers 10 :=
  Book.covers represents10 rfl anchor10 rot10five rot10seven direct10

theorem covers18 : book18.Covers 18 :=
  Book.covers represents18 rfl anchor18 rot18five rot18seven direct18

theorem covers12 : book12.Covers 12 :=
  Book.covers represents12 rfl anchor12 rot12five rot12seven direct12

theorem covers7 : book7.Covers 7 :=
  Book.covers represents7 rfl anchor7 rot7five rot7seven direct7

theorem covers36 : book36.Covers 36 :=
  Book.covers represents36 rfl anchor36 rot36five rot36seven direct36

theorem covers24 : book24.Covers 24 :=
  Book.covers represents24 rfl anchor24 rot24five rot24seven direct24

end HerzogSchonheim.Exponents.Alt7
