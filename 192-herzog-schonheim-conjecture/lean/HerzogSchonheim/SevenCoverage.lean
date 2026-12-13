module

public import HerzogSchonheim.SevenInduction
public import HerzogSchonheim.SevenClass2
public import HerzogSchonheim.SevenClass3
public import HerzogSchonheim.SevenClass4
public import HerzogSchonheim.SevenClass5
public import HerzogSchonheim.SevenClass6
public import HerzogSchonheim.SevenClass7
public import HerzogSchonheim.SevenClass8
public import HerzogSchonheim.SevenClass9
public import HerzogSchonheim.SevenClass10
public import HerzogSchonheim.SevenClass12
public import HerzogSchonheim.SevenClass18
public import HerzogSchonheim.SevenClass20
public import HerzogSchonheim.SevenClass21
public import HerzogSchonheim.SevenClass24
public import HerzogSchonheim.SevenClass36

/-! # Subgroup coverage up to conjugacy -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem represents2 : Reps 2 repr2 := by
  apply assemble (by decide) (by decide) form2
  intro b q he hp
  have hq : q ∈ [2] := prime_options (by decide +kernel) (by decide) he hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · have hb : b = 1 := by omega
    subst b
    refine ⟨repr1,form1,basic_rep,?_⟩
    intro l hl
    simp only [repr1,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl
    · exact ⟨_,cert2x1x0⟩

theorem represents3 : Reps 3 repr3 := by
  apply assemble (by decide) (by decide) form3
  intro b q he hp
  have hq : q ∈ [3] := prime_options (by decide +kernel) (by decide) he hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · have hb : b = 1 := by omega
    subst b
    refine ⟨repr1,form1,basic_rep,?_⟩
    intro l hl
    simp only [repr1,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl
    · exact ⟨_,cert3x1x0⟩

theorem represents4 : Reps 4 repr4 := by
  apply assemble (by decide) (by decide) form4
  intro b q he hp
  have hq : q ∈ [2] := prime_options (by decide +kernel) (by decide) he hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · have hb : b = 2 := by omega
    subst b
    refine ⟨repr2,form2,represents2,?_⟩
    intro l hl
    simp only [repr2,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl
    · exact ⟨_,cert4x2x0⟩

theorem represents5 : Reps 5 repr5 := by
  apply assemble (by decide) (by decide) form5
  intro b q he hp
  have hq : q ∈ [5] := prime_options (by decide +kernel) (by decide) he hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · have hb : b = 1 := by omega
    subst b
    refine ⟨repr1,form1,basic_rep,?_⟩
    intro l hl
    simp only [repr1,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl
    · exact ⟨_,cert5x1x0⟩

theorem represents6 : Reps 6 repr6 := by
  apply assemble (by decide) (by decide) form6
  intro b q he hp
  have hq : q ∈ [2,3] := prime_options (by decide +kernel) (by decide) he hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · have hb : b = 3 := by omega
    subst b
    refine ⟨repr3,form3,represents3,?_⟩
    intro l hl
    simp only [repr3,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl
    · exact ⟨_,cert6x3x0⟩
    · exact ⟨_,cert6x3x1⟩
  · have hb : b = 2 := by omega
    subst b
    refine ⟨repr2,form2,represents2,?_⟩
    intro l hl
    simp only [repr2,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl
    · exact ⟨_,cert6x2x0⟩

theorem represents7 : Reps 7 repr7 := by
  apply assemble (by decide) (by decide) form7
  intro b q he hp
  have hq : q ∈ [7] := prime_options (by decide +kernel) (by decide) he hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · have hb : b = 1 := by omega
    subst b
    refine ⟨repr1,form1,basic_rep,?_⟩
    intro l hl
    simp only [repr1,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl
    · exact ⟨_,cert7x1x0⟩

theorem represents8 : Reps 8 repr8 := by
  apply assemble (by decide) (by decide) form8
  intro b q he hp
  have hq : q ∈ [2] := prime_options (by decide +kernel) (by decide) he hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · have hb : b = 4 := by omega
    subst b
    refine ⟨repr4,form4,represents4,?_⟩
    intro l hl
    simp only [repr4,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl
    · exact ⟨_,cert8x4x0⟩
    · exact ⟨_,cert8x4x1⟩
    · exact ⟨_,cert8x4x2⟩

theorem represents9 : Reps 9 repr9 := by
  apply assemble (by decide) (by decide) form9
  intro b q he hp
  have hq : q ∈ [3] := prime_options (by decide +kernel) (by decide) he hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · have hb : b = 3 := by omega
    subst b
    refine ⟨repr3,form3,represents3,?_⟩
    intro l hl
    simp only [repr3,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl
    · exact ⟨_,cert9x3x0⟩
    · exact ⟨_,cert9x3x1⟩

theorem represents10 : Reps 10 repr10 := by
  apply assemble (by decide) (by decide) form10
  intro b q he hp
  have hq : q ∈ [2,5] := prime_options (by decide +kernel) (by decide) he hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · have hb : b = 5 := by omega
    subst b
    refine ⟨repr5,form5,represents5,?_⟩
    intro l hl
    simp only [repr5,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl
    · exact ⟨_,cert10x5x0⟩
  · have hb : b = 2 := by omega
    subst b
    refine ⟨repr2,form2,represents2,?_⟩
    intro l hl
    simp only [repr2,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl
    · exact ⟨_,cert10x2x0⟩

theorem represents12 : Reps 12 repr12 := by
  apply assemble (by decide) (by decide) form12
  intro b q he hp
  have hq : q ∈ [2,3] := prime_options (by decide +kernel) (by decide) he hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · have hb : b = 6 := by omega
    subst b
    refine ⟨repr6,form6,represents6,?_⟩
    intro l hl
    simp only [repr6,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl
    · exact ⟨_,cert12x6x0⟩
    · exact ⟨_,cert12x6x1⟩
    · exact ⟨_,cert12x6x2⟩
  · have hb : b = 4 := by omega
    subst b
    refine ⟨repr4,form4,represents4,?_⟩
    intro l hl
    simp only [repr4,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl
    · exact ⟨_,cert12x4x0⟩
    · exact ⟨_,cert12x4x1⟩
    · exact ⟨_,cert12x4x2⟩

theorem represents18 : Reps 18 repr18 := by
  apply assemble (by decide) (by decide) form18
  intro b q he hp
  have hq : q ∈ [2,3] := prime_options (by decide +kernel) (by decide) he hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · have hb : b = 9 := by omega
    subst b
    refine ⟨repr9,form9,represents9,?_⟩
    intro l hl
    simp only [repr9,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl
    · exact ⟨_,cert18x9x0⟩
  · have hb : b = 6 := by omega
    subst b
    refine ⟨repr6,form6,represents6,?_⟩
    intro l hl
    simp only [repr6,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl
    · exact ⟨_,cert18x6x0⟩
    · exact ⟨_,cert18x6x1⟩
    · exact ⟨_,cert18x6x2⟩

theorem represents20 : Reps 20 repr20 := by
  apply assemble (by decide) (by decide) form20
  intro b q he hp
  have hq : q ∈ [2,5] := prime_options (by decide +kernel) (by decide) he hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · have hb : b = 10 := by omega
    subst b
    refine ⟨repr10,form10,represents10,?_⟩
    intro l hl
    simp only [repr10,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl
    · exact ⟨_,cert20x10x0⟩
  · have hb : b = 4 := by omega
    subst b
    refine ⟨repr4,form4,represents4,?_⟩
    intro l hl
    simp only [repr4,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl
    · exact ⟨_,cert20x4x0⟩
    · exact ⟨_,cert20x4x1⟩
    · exact ⟨_,cert20x4x2⟩

theorem represents21 : Reps 21 repr21 := by
  apply assemble (by decide) (by decide) form21
  intro b q he hp
  have hq : q ∈ [3,7] := prime_options (by decide +kernel) (by decide) he hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · have hb : b = 7 := by omega
    subst b
    refine ⟨repr7,form7,represents7,?_⟩
    intro l hl
    simp only [repr7,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl
    · exact ⟨_,cert21x7x0⟩
  · have hb : b = 3 := by omega
    subst b
    refine ⟨repr3,form3,represents3,?_⟩
    intro l hl
    simp only [repr3,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl
    · exact ⟨_,cert21x3x0⟩
    · exact ⟨_,cert21x3x1⟩

theorem represents24 : Reps 24 repr24 := by
  apply assemble (by decide) (by decide) form24
  intro b q he hp
  have hq : q ∈ [2,3] := prime_options (by decide +kernel) (by decide) he hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · have hb : b = 12 := by omega
    subst b
    refine ⟨repr12,form12,represents12,?_⟩
    intro l hl
    simp only [repr12,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,cert24x12x0⟩
    · exact ⟨_,cert24x12x1⟩
    · exact ⟨_,cert24x12x2⟩
    · exact ⟨_,cert24x12x3⟩
    · exact ⟨_,cert24x12x4⟩
    · exact ⟨_,cert24x12x5⟩
    · exact ⟨_,cert24x12x6⟩
  · have hb : b = 8 := by omega
    subst b
    refine ⟨repr8,form8,represents8,?_⟩
    intro l hl
    simp only [repr8,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl
    · exact ⟨_,cert24x8x0⟩

theorem represents36 : Reps 36 repr36 := by
  apply assemble (by decide) (by decide) form36
  intro b q he hp
  have hq : q ∈ [2,3] := prime_options (by decide +kernel) (by decide) he hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · have hb : b = 18 := by omega
    subst b
    refine ⟨repr18,form18,represents18,?_⟩
    intro l hl
    simp only [repr18,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl
    · exact ⟨_,cert36x18x0⟩
  · have hb : b = 12 := by omega
    subst b
    refine ⟨repr12,form12,represents12,?_⟩
    intro l hl
    simp only [repr12,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,cert36x12x0⟩
    · exact ⟨_,cert36x12x1⟩
    · exact ⟨_,cert36x12x2⟩
    · exact ⟨_,cert36x12x3⟩
    · exact ⟨_,cert36x12x4⟩
    · exact ⟨_,cert36x12x5⟩
    · exact ⟨_,cert36x12x6⟩


end HerzogSchonheim.Exponents.Alt7
