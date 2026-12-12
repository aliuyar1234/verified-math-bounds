import ES7.PathRules

/-! Generated from the short implication sequences. All geometric side conditions
and every local deduction are checked in these four proof terms. -/
noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S}
set_option maxHeartbeats 2000000


theorem four_cups (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 : ℝ}
    (p0 : F.Path6 true x0 x1 x2 x3 x4 x10)
    (p1 : F.Path6 true x4 x5 x6 x7 x8 x9)
    (p2 : F.Path6 true x11 x12 x13 x14 x15 x16)
    (p3 : F.Path6 true x18 x19 x20 x21 x22 x23)
    (m17 : x17 ∈ F.Q)
    (l9_10 : x9 < x10)
    (l10_11 : x10 < x11)
    (l16_17 : x16 < x17)
    (l17_18 : x17 < x18)
    (t11_17_18 : F.turn false x11 x17 x18) : False := by
  have t0_1_4 := p0.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) p0.lab ((p0.lbd.trans p0.lde).trans p0.lef)
  have t4_6_7 := p1.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) (p1.lab.trans p1.lbd) p1.lde
  have t6_7_8 := p1.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) p1.lde p1.lef
  have t7_8_9 := p1.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) p1.lef p1.lfg
  have t1_4_6 : F.turn false x1 x4 x6 := by
    rcases turn_cases gp false p0.mb p1.ma p1.md ((p0.lbd.trans p0.lde).trans p0.lef) (p1.lab.trans p1.lbd) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x0 x1 x4 x6 x7 x8 x9 from ⟨p0.ma,p0.mb,p1.ma,p1.md,p1.me,p1.mf,p1.mg,p0.lab,((p0.lbd.trans p0.lde).trans p0.lef),(p1.lab.trans p1.lbd),p1.lde,p1.lef,p1.lfg,t0_1_4,bad,t4_6_7,t6_7_8,t7_8_9⟩)).elim
  have t0_1_2 := p0.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) p0.lab p0.lbd
  have t1_2_3 := p0.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p0.lbd p0.lde
  have t2_3_4 := p0.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) p0.lde p0.lef
  have t4_8_9 := p1.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) (((p1.lab.trans p1.lbd).trans p1.lde).trans p1.lef) p1.lfg
  have t3_4_8 : F.turn false x3 x4 x8 := by
    rcases turn_cases gp false p0.me p1.ma p1.mf p0.lef (((p1.lab.trans p1.lbd).trans p1.lde).trans p1.lef) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x0 x1 x2 x3 x4 x8 x9 from ⟨p0.ma,p0.mb,p0.md,p0.me,p1.ma,p1.mf,p1.mg,p0.lab,p0.lbd,p0.lde,p0.lef,(((p1.lab.trans p1.lbd).trans p1.lde).trans p1.lef),p1.lfg,t0_1_2,t1_2_3,t2_3_4,bad,t4_8_9⟩)).elim
  have t3_4_10 := p0.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) p0.lef p0.lfg
  have t4_10_11 : F.turn false x4 x10 x11 := by
    rcases turn_cases gp false p1.ma p0.mg p2.ma p0.lfg l10_11 with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x0 x1 x2 x3 x4 x10 x11 from ⟨p0.ma,p0.mb,p0.md,p0.me,p1.ma,p0.mg,p2.ma,p0.lab,p0.lbd,p0.lde,p0.lef,p0.lfg,l10_11,t0_1_2,t1_2_3,t2_3_4,t3_4_10,bad⟩)).elim
  have t4_10_16 : F.turn false x4 x10 x16 := by
    rcases turn_cases gp false p1.ma p0.mg p2.mg p0.lfg (((((l10_11.trans p2.lab).trans p2.lbd).trans p2.lde).trans p2.lef).trans p2.lfg) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x0 x1 x2 x3 x4 x10 x16 from ⟨p0.ma,p0.mb,p0.md,p0.me,p1.ma,p0.mg,p2.mg,p0.lab,p0.lbd,p0.lde,p0.lef,p0.lfg,(((((l10_11.trans p2.lab).trans p2.lbd).trans p2.lde).trans p2.lef).trans p2.lfg),t0_1_2,t1_2_3,t2_3_4,t3_4_10,bad⟩)).elim
  have t4_5_6 := p1.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) p1.lab p1.lbd
  have t5_6_7 := p1.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p1.lbd p1.lde
  have t8_9_10 : F.turn false x8 x9 x10 := by
    rcases turn_cases gp false p1.mf p1.mg p0.mg p1.lfg l9_10 with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x4 x5 x6 x7 x8 x9 x10 from ⟨p1.ma,p1.mb,p1.md,p1.me,p1.mf,p1.mg,p0.mg,p1.lab,p1.lbd,p1.lde,p1.lef,p1.lfg,l9_10,t4_5_6,t5_6_7,t6_7_8,t7_8_9,bad⟩)).elim
  have t11_12_13 := p2.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) p2.lab p2.lbd
  have t12_13_14 := p2.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p2.lbd p2.lde
  have t13_14_15 := p2.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) p2.lde p2.lef
  have t14_15_16 := p2.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) p2.lef p2.lfg
  have t10_11_12 : F.turn false x10 x11 x12 := by
    rcases turn_cases gp false p0.mg p2.ma p2.mb l10_11 p2.lab with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x10 x11 x12 x13 x14 x15 x16 from ⟨p0.mg,p2.ma,p2.mb,p2.md,p2.me,p2.mf,p2.mg,l10_11,p2.lab,p2.lbd,p2.lde,p2.lef,p2.lfg,bad,t11_12_13,t12_13_14,t13_14_15,t14_15_16⟩)).elim
  have t14_15_18 : F.turn false x14 x15 x18 := by
    rcases turn_cases gp false p2.me p2.mf p3.ma p2.lef ((p2.lfg.trans l16_17).trans l17_18) with pos | bad
    · exact pos
    exact (clash63 avoid (show F.Path6 true x11 x12 x13 x14 x15 x18 from ⟨p2.ma,p2.mb,p2.md,p2.me,p2.mf,p3.ma,p2.lab,p2.lbd,p2.lde,p2.lef,((p2.lfg.trans l16_17).trans l17_18),t11_12_13,t12_13_14,t13_14_15,bad⟩) (show F.Path3 false x11 x17 x18 from ⟨p2.ma,m17,p3.ma,(((((p2.lab.trans p2.lbd).trans p2.lde).trans p2.lef).trans p2.lfg).trans l16_17),l17_18,t11_17_18⟩)).elim
  have t18_19_20 := p3.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) p3.lab p3.lbd
  have t19_20_21 := p3.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p3.lbd p3.lde
  have t20_21_22 := p3.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) p3.lde p3.lef
  have t21_22_23 := p3.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) p3.lef p3.lfg
  have t14_18_19 : F.turn false x14 x18 x19 := by
    rcases turn_cases gp false p2.me p3.ma p3.mb (((p2.lef.trans p2.lfg).trans l16_17).trans l17_18) p3.lab with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x14 x18 x19 x20 x21 x22 x23 from ⟨p2.me,p3.ma,p3.mb,p3.md,p3.me,p3.mf,p3.mg,(((p2.lef.trans p2.lfg).trans l16_17).trans l17_18),p3.lab,p3.lbd,p3.lde,p3.lef,p3.lfg,bad,t18_19_20,t19_20_21,t20_21_22,t21_22_23⟩)).elim
  have t15_16_23 : F.turn false x15 x16 x23 := by
    rcases turn_cases gp false p2.mf p2.mg p3.mg p2.lfg ((((((l16_17.trans l17_18).trans p3.lab).trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x11 x12 x13 x14 x15 x16 x23 from ⟨p2.ma,p2.mb,p2.md,p2.me,p2.mf,p2.mg,p3.mg,p2.lab,p2.lbd,p2.lde,p2.lef,p2.lfg,((((((l16_17.trans l17_18).trans p3.lab).trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg),t11_12_13,t12_13_14,t13_14_15,t14_15_16,bad⟩)).elim
  have t17_18_19 : F.turn false x17 x18 x19 := by
    rcases turn_cases gp false m17 p3.ma p3.mb l17_18 p3.lab with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x17 x18 x19 x20 x21 x22 x23 from ⟨m17,p3.ma,p3.mb,p3.md,p3.me,p3.mf,p3.mg,l17_18,p3.lab,p3.lbd,p3.lde,p3.lef,p3.lfg,bad,t18_19_20,t19_20_21,t20_21_22,t21_22_23⟩)).elim
  have t1_4_10 := p0.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) ((p0.lbd.trans p0.lde).trans p0.lef) p0.lfg
  have t4_6_10 : F.turn true x4 x6 x10 := by
    rcases turn_cases gp true p1.ma p1.md p0.mg (p1.lab.trans p1.lbd) (((p1.lde.trans p1.lef).trans p1.lfg).trans l9_10) with pos | bad
    · exact pos
    exact ((join p0.mb p1.ma p1.md p0.mg ((p0.lbd.trans p0.lde).trans p0.lef) (p1.lab.trans p1.lbd) (((p1.lde.trans p1.lef).trans p1.lfg).trans l9_10) t1_4_6 bad).1.flip t1_4_10).elim
  have t1_6_10 : F.turn true x1 x6 x10 := by
    rcases turn_cases gp true p0.mb p1.md p0.mg ((((p0.lbd.trans p0.lde).trans p0.lef).trans p1.lab).trans p1.lbd) (((p1.lde.trans p1.lef).trans p1.lfg).trans l9_10) with pos | bad
    · exact pos
    exact ((skip_right p0.mb p1.ma p1.md p0.mg ((p0.lbd.trans p0.lde).trans p0.lef) (p1.lab.trans p1.lbd) (((p1.lde.trans p1.lef).trans p1.lfg).trans l9_10) t1_4_6 bad).flip t1_4_10).elim
  have t4_8_10 : F.turn true x4 x8 x10 := by
    rcases turn_cases gp true p1.ma p1.mf p0.mg (((p1.lab.trans p1.lbd).trans p1.lde).trans p1.lef) (p1.lfg.trans l9_10) with pos | bad
    · exact pos
    exact ((join p0.me p1.ma p1.mf p0.mg p0.lef (((p1.lab.trans p1.lbd).trans p1.lde).trans p1.lef) (p1.lfg.trans l9_10) t3_4_8 bad).1.flip t3_4_10).elim
  have t3_8_10 : F.turn true x3 x8 x10 := by
    rcases turn_cases gp true p0.me p1.mf p0.mg ((((p0.lef.trans p1.lab).trans p1.lbd).trans p1.lde).trans p1.lef) (p1.lfg.trans l9_10) with pos | bad
    · exact pos
    exact ((skip_right p0.me p1.ma p1.mf p0.mg p0.lef (((p1.lab.trans p1.lbd).trans p1.lde).trans p1.lef) (p1.lfg.trans l9_10) t3_4_8 bad).flip t3_4_10).elim
  have t6_10_16 : F.turn false x6 x10 x16 := by
    rcases turn_cases gp false p1.md p0.mg p2.mg (((p1.lde.trans p1.lef).trans p1.lfg).trans l9_10) (((((l10_11.trans p2.lab).trans p2.lbd).trans p2.lde).trans p2.lef).trans p2.lfg) with pos | bad
    · exact pos
    exact ((join p1.ma p1.md p0.mg p2.mg (p1.lab.trans p1.lbd) (((p1.lde.trans p1.lef).trans p1.lfg).trans l9_10) (((((l10_11.trans p2.lab).trans p2.lbd).trans p2.lde).trans p2.lef).trans p2.lfg) t4_6_10 bad).2.flip t4_10_16).elim
  have t8_10_16 : F.turn false x8 x10 x16 := by
    rcases turn_cases gp false p1.mf p0.mg p2.mg (p1.lfg.trans l9_10) (((((l10_11.trans p2.lab).trans p2.lbd).trans p2.lde).trans p2.lef).trans p2.lfg) with pos | bad
    · exact pos
    exact ((join p1.ma p1.mf p0.mg p2.mg (((p1.lab.trans p1.lbd).trans p1.lde).trans p1.lef) (p1.lfg.trans l9_10) (((((l10_11.trans p2.lab).trans p2.lbd).trans p2.lde).trans p2.lef).trans p2.lfg) t4_8_10 bad).2.flip t4_10_16).elim
  have t14_15_19 : F.turn false x14 x15 x19 := by
    rcases turn_cases gp false p2.me p2.mf p3.mb p2.lef (((p2.lfg.trans l16_17).trans l17_18).trans p3.lab) with pos | bad
    · exact pos
    exact ((skip_right p2.me p2.mf p3.ma p3.mb p2.lef ((p2.lfg.trans l16_17).trans l17_18) p3.lab t14_15_18 t14_18_19).flip bad).elim
  have t6_7_12 : F.turn false x6 x7 x12 := by
    rcases turn_cases gp false p1.md p1.me p2.mb p1.lde ((((p1.lef.trans p1.lfg).trans l9_10).trans l10_11).trans p2.lab) with pos | bad
    · exact pos
    exact (clash54 avoid (show F.Path5 true x4 x5 x6 x7 x12 from ⟨p1.ma,p1.mb,p1.md,p1.me,p2.mb,p1.lab,p1.lbd,p1.lde,((((p1.lef.trans p1.lfg).trans l9_10).trans l10_11).trans p2.lab),t4_5_6,t5_6_7,bad⟩) (show F.Path4 false x4 x10 x11 x12 from ⟨p1.ma,p0.mg,p2.ma,p2.mb,p0.lfg,l10_11,p2.lab,t4_10_11,t10_11_12⟩)).elim
  have t5_6_8 := p1.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) p1.lbd (p1.lde.trans p1.lef)
  have t6_8_12 : F.turn false x6 x8 x12 := by
    rcases turn_cases gp false p1.md p1.mf p2.mb (p1.lde.trans p1.lef) (((p1.lfg.trans l9_10).trans l10_11).trans p2.lab) with pos | bad
    · exact pos
    exact (clash54 avoid (show F.Path5 true x4 x5 x6 x8 x12 from ⟨p1.ma,p1.mb,p1.md,p1.mf,p2.mb,p1.lab,p1.lbd,(p1.lde.trans p1.lef),(((p1.lfg.trans l9_10).trans l10_11).trans p2.lab),t4_5_6,t5_6_8,bad⟩) (show F.Path4 false x4 x10 x11 x12 from ⟨p1.ma,p0.mg,p2.ma,p2.mb,p0.lfg,l10_11,p2.lab,t4_10_11,t10_11_12⟩)).elim
  have t6_12_13 : F.turn false x6 x12 x13 := by
    rcases turn_cases gp false p1.md p2.mb p2.md (((((p1.lde.trans p1.lef).trans p1.lfg).trans l9_10).trans l10_11).trans p2.lab) p2.lbd with pos | bad
    · exact pos
    exact (clash63 avoid (show F.Path6 true x6 x12 x13 x14 x15 x16 from ⟨p1.md,p2.mb,p2.md,p2.me,p2.mf,p2.mg,(((((p1.lde.trans p1.lef).trans p1.lfg).trans l9_10).trans l10_11).trans p2.lab),p2.lbd,p2.lde,p2.lef,p2.lfg,bad,t12_13_14,t13_14_15,t14_15_16⟩) (show F.Path3 false x6 x10 x16 from ⟨p1.md,p0.mg,p2.mg,(((p1.lde.trans p1.lef).trans p1.lfg).trans l9_10),(((((l10_11.trans p2.lab).trans p2.lbd).trans p2.lde).trans p2.lef).trans p2.lfg),t6_10_16⟩)).elim
  have t13_14_19 : F.turn false x13 x14 x19 := by
    rcases turn_cases gp false p2.md p2.me p3.mb p2.lde ((((p2.lef.trans p2.lfg).trans l16_17).trans l17_18).trans p3.lab) with pos | bad
    · exact pos
    exact (clash54 avoid (show F.Path5 true x11 x12 x13 x14 x19 from ⟨p2.ma,p2.mb,p2.md,p2.me,p3.mb,p2.lab,p2.lbd,p2.lde,((((p2.lef.trans p2.lfg).trans l16_17).trans l17_18).trans p3.lab),t11_12_13,t12_13_14,bad⟩) (show F.Path4 false x11 x17 x18 x19 from ⟨p2.ma,m17,p3.ma,p3.mb,(((((p2.lab.trans p2.lbd).trans p2.lde).trans p2.lef).trans p2.lfg).trans l16_17),l17_18,p3.lab,t11_17_18,t17_18_19⟩)).elim
  have t15_19_20 : F.turn false x15 x19 x20 := by
    rcases turn_cases gp false p2.mf p3.mb p3.md (((p2.lfg.trans l16_17).trans l17_18).trans p3.lab) p3.lbd with pos | bad
    · exact pos
    exact (clash63 avoid (show F.Path6 true x15 x19 x20 x21 x22 x23 from ⟨p2.mf,p3.mb,p3.md,p3.me,p3.mf,p3.mg,(((p2.lfg.trans l16_17).trans l17_18).trans p3.lab),p3.lbd,p3.lde,p3.lef,p3.lfg,bad,t19_20_21,t20_21_22,t21_22_23⟩) (show F.Path3 false x15 x16 x23 from ⟨p2.mf,p2.mg,p3.mg,p2.lfg,((((((l16_17.trans l17_18).trans p3.lab).trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg),t15_16_23⟩)).elim
  have t6_7_13 : F.turn false x6 x7 x13 := by
    rcases turn_cases gp false p1.md p1.me p2.md p1.lde (((((p1.lef.trans p1.lfg).trans l9_10).trans l10_11).trans p2.lab).trans p2.lbd) with pos | bad
    · exact pos
    exact ((skip_right p1.md p1.me p2.mb p2.md p1.lde ((((p1.lef.trans p1.lfg).trans l9_10).trans l10_11).trans p2.lab) p2.lbd t6_7_12 t6_12_13).flip bad).elim
  have t6_8_13 : F.turn false x6 x8 x13 := by
    rcases turn_cases gp false p1.md p1.mf p2.md (p1.lde.trans p1.lef) ((((p1.lfg.trans l9_10).trans l10_11).trans p2.lab).trans p2.lbd) with pos | bad
    · exact pos
    exact ((skip_right p1.md p1.mf p2.mb p2.md (p1.lde.trans p1.lef) (((p1.lfg.trans l9_10).trans l10_11).trans p2.lab) p2.lbd t6_8_12 t6_12_13).flip bad).elim
  have t14_19_20 : F.turn false x14 x19 x20 := by
    rcases turn_cases gp false p2.me p3.mb p3.md ((((p2.lef.trans p2.lfg).trans l16_17).trans l17_18).trans p3.lab) p3.lbd with pos | bad
    · exact pos
    exact ((join p2.me p2.mf p3.mb p3.md p2.lef (((p2.lfg.trans l16_17).trans l17_18).trans p3.lab) p3.lbd t14_15_19 t15_19_20).2.flip bad).elim
  have t14_15_20 : F.turn false x14 x15 x20 := by
    rcases turn_cases gp false p2.me p2.mf p3.md p2.lef ((((p2.lfg.trans l16_17).trans l17_18).trans p3.lab).trans p3.lbd) with pos | bad
    · exact pos
    exact ((join p2.me p2.mf p3.mb p3.md p2.lef (((p2.lfg.trans l16_17).trans l17_18).trans p3.lab) p3.lbd t14_15_19 t15_19_20).1.flip bad).elim
  have t7_13_14 : F.turn true x7 x13 x14 := by
    rcases turn_cases gp true p1.me p2.md p2.me (((((p1.lef.trans p1.lfg).trans l9_10).trans l10_11).trans p2.lab).trans p2.lbd) p2.lde with pos | bad
    · exact pos
    exact (clash6 avoid (show F.Path6 false x6 x7 x13 x14 x19 x20 from ⟨p1.md,p1.me,p2.md,p2.me,p3.mb,p3.md,p1.lde,(((((p1.lef.trans p1.lfg).trans l9_10).trans l10_11).trans p2.lab).trans p2.lbd),p2.lde,((((p2.lef.trans p2.lfg).trans l16_17).trans l17_18).trans p3.lab),p3.lbd,t6_7_13,bad,t13_14_19,t14_19_20⟩)).elim
  have t8_13_14 : F.turn true x8 x13 x14 := by
    rcases turn_cases gp true p1.mf p2.md p2.me ((((p1.lfg.trans l9_10).trans l10_11).trans p2.lab).trans p2.lbd) p2.lde with pos | bad
    · exact pos
    exact (clash6 avoid (show F.Path6 false x6 x8 x13 x14 x19 x20 from ⟨p1.md,p1.mf,p2.md,p2.me,p3.mb,p3.md,(p1.lde.trans p1.lef),((((p1.lfg.trans l9_10).trans l10_11).trans p2.lab).trans p2.lbd),p2.lde,((((p2.lef.trans p2.lfg).trans l16_17).trans l17_18).trans p3.lab),p3.lbd,t6_8_13,bad,t13_14_19,t14_19_20⟩)).elim
  have t7_8_10 : F.turn true x7 x8 x10 := by
    rcases turn_cases gp true p1.me p1.mf p0.mg p1.lef (p1.lfg.trans l9_10) with pos | bad
    · exact pos
    exact (clash54 avoid (show F.Path5 true x7 x13 x14 x15 x16 from ⟨p1.me,p2.md,p2.me,p2.mf,p2.mg,(((((p1.lef.trans p1.lfg).trans l9_10).trans l10_11).trans p2.lab).trans p2.lbd),p2.lde,p2.lef,p2.lfg,t7_13_14,t13_14_15,t14_15_16⟩) (show F.Path4 false x7 x8 x10 x16 from ⟨p1.me,p1.mf,p0.mg,p2.mg,p1.lef,(p1.lfg.trans l9_10),(((((l10_11.trans p2.lab).trans p2.lbd).trans p2.lde).trans p2.lef).trans p2.lfg),bad,t8_10_16⟩)).elim
  have t9_10_16 : F.turn true x9 x10 x16 := by
    rcases turn_cases gp true p1.mg p0.mg p2.mg l9_10 (((((l10_11.trans p2.lab).trans p2.lbd).trans p2.lde).trans p2.lef).trans p2.lfg) with pos | bad
    · exact pos
    exact (clash54 avoid (show F.Path5 true x8 x13 x14 x15 x16 from ⟨p1.mf,p2.md,p2.me,p2.mf,p2.mg,((((p1.lfg.trans l9_10).trans l10_11).trans p2.lab).trans p2.lbd),p2.lde,p2.lef,p2.lfg,t8_13_14,t13_14_15,t14_15_16⟩) (show F.Path4 false x8 x9 x10 x16 from ⟨p1.mf,p1.mg,p0.mg,p2.mg,p1.lfg,l9_10,(((((l10_11.trans p2.lab).trans p2.lbd).trans p2.lde).trans p2.lef).trans p2.lfg),t8_9_10,bad⟩)).elim
  have t4_9_16 : F.turn false x4 x9 x16 := by
    rcases turn_cases gp false p1.ma p1.mg p2.mg ((((p1.lab.trans p1.lbd).trans p1.lde).trans p1.lef).trans p1.lfg) ((((((l9_10.trans l10_11).trans p2.lab).trans p2.lbd).trans p2.lde).trans p2.lef).trans p2.lfg) with pos | bad
    · exact pos
    exact ((skip_left p1.ma p1.mg p0.mg p2.mg ((((p1.lab.trans p1.lbd).trans p1.lde).trans p1.lef).trans p1.lfg) l9_10 (((((l10_11.trans p2.lab).trans p2.lbd).trans p2.lde).trans p2.lef).trans p2.lfg) bad t9_10_16).flip t4_10_16).elim
  have t4_9_10 : F.turn false x4 x9 x10 := by
    rcases turn_cases gp false p1.ma p1.mg p0.mg ((((p1.lab.trans p1.lbd).trans p1.lde).trans p1.lef).trans p1.lfg) l9_10 with pos | bad
    · exact pos
    exact ((join p1.ma p1.mg p0.mg p2.mg ((((p1.lab.trans p1.lbd).trans p1.lde).trans p1.lef).trans p1.lfg) l9_10 (((((l10_11.trans p2.lab).trans p2.lbd).trans p2.lde).trans p2.lef).trans p2.lfg) bad t9_10_16).2.flip t4_10_16).elim
  exact clash63 avoid (show F.Path6 true x4 x5 x6 x7 x8 x10 from ⟨p1.ma,p1.mb,p1.md,p1.me,p1.mf,p0.mg,p1.lab,p1.lbd,p1.lde,p1.lef,(p1.lfg.trans l9_10),t4_5_6,t5_6_7,t6_7_8,t7_8_10⟩) (show F.Path3 false x4 x9 x10 from ⟨p1.ma,p1.mg,p0.mg,((((p1.lab.trans p1.lbd).trans p1.lde).trans p1.lef).trans p1.lfg),l9_10,t4_9_10⟩)

theorem last_gap (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 : ℝ}
    (p0 : F.Path6 true x0 x1 x2 x3 x4 x10)
    (p1 : F.Path6 true x0 x1 x2 x3 x4 x11)
    (p2 : F.Path6 true x4 x5 x6 x7 x8 x9)
    (p3 : F.Path6 true x12 x13 x14 x15 x16 x17)
    (p4 : F.Path6 true x18 x19 x20 x21 x22 x23)
    (p5 : F.Path5 true x0 x10 x11 x12 x18)
    (l9_10 : x9 < x10)
    (l17_18 : x17 < x18)
    (t12_18_19 : F.turn false x12 x18 x19) : False := by
  have t18_19_20 := p4.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) p4.lab p4.lbd
  have t19_20_21 := p4.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p4.lbd p4.lde
  have t20_21_22 := p4.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) p4.lde p4.lef
  have t21_22_23 := p4.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) p4.lef p4.lfg
  have t0_18_19 : F.turn false x0 x18 x19 := by
    rcases turn_cases gp false p5.ma p5.mf p4.mb ((((((p1.lab.trans p1.lbd).trans p1.lde).trans p1.lef).trans p1.lfg).trans p5.lde).trans p5.lef) p4.lab with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x0 x18 x19 x20 x21 x22 x23 from ⟨p5.ma,p5.mf,p4.mb,p4.md,p4.me,p4.mf,p4.mg,((((((p1.lab.trans p1.lbd).trans p1.lde).trans p1.lef).trans p1.lfg).trans p5.lde).trans p5.lef),p4.lab,p4.lbd,p4.lde,p4.lef,p4.lfg,bad,t18_19_20,t19_20_21,t20_21_22,t21_22_23⟩)).elim
  have t0_1_2 := p1.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) p1.lab p1.lbd
  have t1_2_3 := p1.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p1.lbd p1.lde
  have t2_3_4 := p1.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) p1.lde p1.lef
  have t4_8_9 := p2.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) (((p2.lab.trans p2.lbd).trans p2.lde).trans p2.lef) p2.lfg
  have t3_4_8 : F.turn false x3 x4 x8 := by
    rcases turn_cases gp false p1.me p2.ma p2.mf p1.lef (((p2.lab.trans p2.lbd).trans p2.lde).trans p2.lef) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x0 x1 x2 x3 x4 x8 x9 from ⟨p5.ma,p1.mb,p1.md,p1.me,p2.ma,p2.mf,p2.mg,p1.lab,p1.lbd,p1.lde,p1.lef,(((p2.lab.trans p2.lbd).trans p2.lde).trans p2.lef),p2.lfg,t0_1_2,t1_2_3,t2_3_4,bad,t4_8_9⟩)).elim
  have t2_3_11 := p1.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) p1.lde (p1.lef.trans p1.lfg)
  have t11_12_18 := p5.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))) p5.lde p5.lef
  have t3_11_12 : F.turn false x3 x11 x12 := by
    rcases turn_cases gp false p1.me p5.md p5.me (p1.lef.trans p1.lfg) p5.lde with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x0 x1 x2 x3 x11 x12 x18 from ⟨p5.ma,p1.mb,p1.md,p1.me,p5.md,p5.me,p5.mf,p1.lab,p1.lbd,p1.lde,(p1.lef.trans p1.lfg),p5.lde,p5.lef,t0_1_2,t1_2_3,t2_3_11,bad,t11_12_18⟩)).elim
  have t3_4_10 := p0.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) p1.lef p0.lfg
  have t4_10_11 : F.turn false x4 x10 x11 := by
    rcases turn_cases gp false p2.ma p5.mb p5.md p0.lfg p5.lbd with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x0 x1 x2 x3 x4 x10 x11 from ⟨p5.ma,p1.mb,p1.md,p1.me,p2.ma,p5.mb,p5.md,p1.lab,p1.lbd,p1.lde,p1.lef,p0.lfg,p5.lbd,t0_1_2,t1_2_3,t2_3_4,t3_4_10,bad⟩)).elim
  have t4_10_12 : F.turn false x4 x10 x12 := by
    rcases turn_cases gp false p2.ma p5.mb p5.me p0.lfg (p5.lbd.trans p5.lde) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x0 x1 x2 x3 x4 x10 x12 from ⟨p5.ma,p1.mb,p1.md,p1.me,p2.ma,p5.mb,p5.me,p1.lab,p1.lbd,p1.lde,p1.lef,p0.lfg,(p5.lbd.trans p5.lde),t0_1_2,t1_2_3,t2_3_4,t3_4_10,bad⟩)).elim
  have t3_4_11 := p1.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) p1.lef p1.lfg
  have t4_11_12 : F.turn false x4 x11 x12 := by
    rcases turn_cases gp false p2.ma p5.md p5.me p1.lfg p5.lde with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x0 x1 x2 x3 x4 x11 x12 from ⟨p5.ma,p1.mb,p1.md,p1.me,p2.ma,p5.md,p5.me,p1.lab,p1.lbd,p1.lde,p1.lef,p1.lfg,p5.lde,t0_1_2,t1_2_3,t2_3_4,t3_4_11,bad⟩)).elim
  have t4_11_17 : F.turn false x4 x11 x17 := by
    rcases turn_cases gp false p2.ma p5.md p3.mg p1.lfg (((((p5.lde.trans p3.lab).trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x0 x1 x2 x3 x4 x11 x17 from ⟨p5.ma,p1.mb,p1.md,p1.me,p2.ma,p5.md,p3.mg,p1.lab,p1.lbd,p1.lde,p1.lef,p1.lfg,(((((p5.lde.trans p3.lab).trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg),t0_1_2,t1_2_3,t2_3_4,t3_4_11,bad⟩)).elim
  have t0_10_12 := p5.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p5.lab (p5.lbd.trans p5.lde)
  have t12_14_15 := p3.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) (p3.lab.trans p3.lbd) p3.lde
  have t14_15_16 := p3.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) p3.lde p3.lef
  have t15_16_17 := p3.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) p3.lef p3.lfg
  have t10_12_14 : F.turn false x10 x12 x14 := by
    rcases turn_cases gp false p5.mb p5.me p3.md (p5.lbd.trans p5.lde) (p3.lab.trans p3.lbd) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x0 x10 x12 x14 x15 x16 x17 from ⟨p5.ma,p5.mb,p5.me,p3.md,p3.me,p3.mf,p3.mg,p5.lab,(p5.lbd.trans p5.lde),(p3.lab.trans p3.lbd),p3.lde,p3.lef,p3.lfg,t0_10_12,bad,t12_14_15,t14_15_16,t15_16_17⟩)).elim
  have t0_10_11 := p5.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) p5.lab p5.lbd
  have t10_11_12 := p5.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p5.lbd p5.lde
  have t12_15_16 := p3.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) ((p3.lab.trans p3.lbd).trans p3.lde) p3.lef
  have t11_12_15 : F.turn false x11 x12 x15 := by
    rcases turn_cases gp false p5.md p5.me p3.me p5.lde ((p3.lab.trans p3.lbd).trans p3.lde) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x0 x10 x11 x12 x15 x16 x17 from ⟨p5.ma,p5.mb,p5.md,p5.me,p3.me,p3.mf,p3.mg,p5.lab,p5.lbd,p5.lde,((p3.lab.trans p3.lbd).trans p3.lde),p3.lef,p3.lfg,t0_10_11,t10_11_12,bad,t12_15_16,t15_16_17⟩)).elim
  have t18_20_21 := p4.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) (p4.lab.trans p4.lbd) p4.lde
  have t12_18_20 : F.turn false x12 x18 x20 := by
    rcases turn_cases gp false p5.me p5.mf p4.md p5.lef (p4.lab.trans p4.lbd) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x0 x10 x11 x12 x18 x20 x21 from ⟨p5.ma,p5.mb,p5.md,p5.me,p5.mf,p4.md,p4.me,p5.lab,p5.lbd,p5.lde,p5.lef,(p4.lab.trans p4.lbd),p4.lde,t0_10_11,t10_11_12,t11_12_18,bad,t18_20_21⟩)).elim
  have t12_13_14 := p3.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) p3.lab p3.lbd
  have t13_14_15 := p3.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p3.lbd p3.lde
  have t15_16_19 : F.turn false x15 x16 x19 := by
    rcases turn_cases gp false p3.me p3.mf p4.mb p3.lef ((p3.lfg.trans l17_18).trans p4.lab) with pos | bad
    · exact pos
    exact (clash63 avoid (show F.Path6 true x12 x13 x14 x15 x16 x19 from ⟨p5.me,p3.mb,p3.md,p3.me,p3.mf,p4.mb,p3.lab,p3.lbd,p3.lde,p3.lef,((p3.lfg.trans l17_18).trans p4.lab),t12_13_14,t13_14_15,t14_15_16,bad⟩) (show F.Path3 false x12 x18 x19 from ⟨p5.me,p5.mf,p4.mb,p5.lef,p4.lab,t12_18_19⟩)).elim
  have t15_16_20 : F.turn false x15 x16 x20 := by
    rcases turn_cases gp false p3.me p3.mf p4.md p3.lef (((p3.lfg.trans l17_18).trans p4.lab).trans p4.lbd) with pos | bad
    · exact pos
    exact (clash63 avoid (show F.Path6 true x12 x13 x14 x15 x16 x20 from ⟨p5.me,p3.mb,p3.md,p3.me,p3.mf,p4.md,p3.lab,p3.lbd,p3.lde,p3.lef,(((p3.lfg.trans l17_18).trans p4.lab).trans p4.lbd),t12_13_14,t13_14_15,t14_15_16,bad⟩) (show F.Path3 false x12 x18 x20 from ⟨p5.me,p5.mf,p4.md,p5.lef,(p4.lab.trans p4.lbd),t12_18_20⟩)).elim
  have t16_17_18 : F.turn false x16 x17 x18 := by
    rcases turn_cases gp false p3.mf p3.mg p5.mf p3.lfg l17_18 with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x12 x13 x14 x15 x16 x17 x18 from ⟨p5.me,p3.mb,p3.md,p3.me,p3.mf,p3.mg,p5.mf,p3.lab,p3.lbd,p3.lde,p3.lef,p3.lfg,l17_18,t12_13_14,t13_14_15,t14_15_16,t15_16_17,bad⟩)).elim
  have t16_17_23 : F.turn false x16 x17 x23 := by
    rcases turn_cases gp false p3.mf p3.mg p4.mg p3.lfg (((((l17_18.trans p4.lab).trans p4.lbd).trans p4.lde).trans p4.lef).trans p4.lfg) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x12 x13 x14 x15 x16 x17 x23 from ⟨p5.me,p3.mb,p3.md,p3.me,p3.mf,p3.mg,p4.mg,p3.lab,p3.lbd,p3.lde,p3.lef,p3.lfg,(((((l17_18.trans p4.lab).trans p4.lbd).trans p4.lde).trans p4.lef).trans p4.lfg),t12_13_14,t13_14_15,t14_15_16,t15_16_17,bad⟩)).elim
  have t17_18_19 : F.turn false x17 x18 x19 := by
    rcases turn_cases gp false p3.mg p5.mf p4.mb l17_18 p4.lab with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x17 x18 x19 x20 x21 x22 x23 from ⟨p3.mg,p5.mf,p4.mb,p4.md,p4.me,p4.mf,p4.mg,l17_18,p4.lab,p4.lbd,p4.lde,p4.lef,p4.lfg,bad,t18_19_20,t19_20_21,t20_21_22,t21_22_23⟩)).elim
  have t4_8_11 : F.turn true x4 x8 x11 := by
    rcases turn_cases gp true p2.ma p2.mf p5.md (((p2.lab.trans p2.lbd).trans p2.lde).trans p2.lef) ((p2.lfg.trans l9_10).trans p5.lbd) with pos | bad
    · exact pos
    exact ((join p1.me p2.ma p2.mf p5.md p1.lef (((p2.lab.trans p2.lbd).trans p2.lde).trans p2.lef) ((p2.lfg.trans l9_10).trans p5.lbd) t3_4_8 bad).1.flip t3_4_11).elim
  have t3_8_11 : F.turn true x3 x8 x11 := by
    rcases turn_cases gp true p1.me p2.mf p5.md ((((p1.lef.trans p2.lab).trans p2.lbd).trans p2.lde).trans p2.lef) ((p2.lfg.trans l9_10).trans p5.lbd) with pos | bad
    · exact pos
    exact ((skip_right p1.me p2.ma p2.mf p5.md p1.lef (((p2.lab.trans p2.lbd).trans p2.lde).trans p2.lef) ((p2.lfg.trans l9_10).trans p5.lbd) t3_4_8 bad).flip t3_4_11).elim
  have t8_11_12 : F.turn false x8 x11 x12 := by
    rcases turn_cases gp false p2.mf p5.md p5.me ((p2.lfg.trans l9_10).trans p5.lbd) p5.lde with pos | bad
    · exact pos
    exact ((join p1.me p2.mf p5.md p5.me ((((p1.lef.trans p2.lab).trans p2.lbd).trans p2.lde).trans p2.lef) ((p2.lfg.trans l9_10).trans p5.lbd) p5.lde t3_8_11 bad).2.flip t3_11_12).elim
  have t8_11_17 : F.turn false x8 x11 x17 := by
    rcases turn_cases gp false p2.mf p5.md p3.mg ((p2.lfg.trans l9_10).trans p5.lbd) (((((p5.lde.trans p3.lab).trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg) with pos | bad
    · exact pos
    exact ((join p2.ma p2.mf p5.md p3.mg (((p2.lab.trans p2.lbd).trans p2.lde).trans p2.lef) ((p2.lfg.trans l9_10).trans p5.lbd) (((((p5.lde.trans p3.lab).trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg) t4_8_11 bad).2.flip t4_11_17).elim
  have t4_5_6 := p2.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) p2.lab p2.lbd
  have t5_6_7 := p2.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p2.lbd p2.lde
  have t6_7_14 : F.turn false x6 x7 x14 := by
    rcases turn_cases gp false p2.md p2.me p3.md p2.lde ((((((p2.lef.trans p2.lfg).trans l9_10).trans p5.lbd).trans p5.lde).trans p3.lab).trans p3.lbd) with pos | bad
    · exact pos
    exact (clash54 avoid (show F.Path5 true x4 x5 x6 x7 x14 from ⟨p2.ma,p2.mb,p2.md,p2.me,p3.md,p2.lab,p2.lbd,p2.lde,((((((p2.lef.trans p2.lfg).trans l9_10).trans p5.lbd).trans p5.lde).trans p3.lab).trans p3.lbd),t4_5_6,t5_6_7,bad⟩) (show F.Path4 false x4 x10 x12 x14 from ⟨p2.ma,p5.mb,p5.me,p3.md,p0.lfg,(p5.lbd.trans p5.lde),(p3.lab.trans p3.lbd),t4_10_12,t10_12_14⟩)).elim
  have t6_7_15 : F.turn false x6 x7 x15 := by
    rcases turn_cases gp false p2.md p2.me p3.me p2.lde (((((((p2.lef.trans p2.lfg).trans l9_10).trans p5.lbd).trans p5.lde).trans p3.lab).trans p3.lbd).trans p3.lde) with pos | bad
    · exact pos
    exact (clash54 avoid (show F.Path5 true x4 x5 x6 x7 x15 from ⟨p2.ma,p2.mb,p2.md,p2.me,p3.me,p2.lab,p2.lbd,p2.lde,(((((((p2.lef.trans p2.lfg).trans l9_10).trans p5.lbd).trans p5.lde).trans p3.lab).trans p3.lbd).trans p3.lde),t4_5_6,t5_6_7,bad⟩) (show F.Path4 false x4 x11 x12 x15 from ⟨p2.ma,p5.md,p5.me,p3.me,p1.lfg,p5.lde,((p3.lab.trans p3.lbd).trans p3.lde),t4_11_12,t11_12_15⟩)).elim
  have t6_7_8 := p2.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) p2.lde p2.lef
  have t7_8_11 : F.turn false x7 x8 x11 := by
    rcases turn_cases gp false p2.me p2.mf p5.md p2.lef ((p2.lfg.trans l9_10).trans p5.lbd) with pos | bad
    · exact pos
    exact (clash63 avoid (show F.Path6 true x4 x5 x6 x7 x8 x11 from ⟨p2.ma,p2.mb,p2.md,p2.me,p2.mf,p5.md,p2.lab,p2.lbd,p2.lde,p2.lef,((p2.lfg.trans l9_10).trans p5.lbd),t4_5_6,t5_6_7,t6_7_8,bad⟩) (show F.Path3 false x4 x10 x11 from ⟨p2.ma,p5.mb,p5.md,p0.lfg,p5.lbd,t4_10_11⟩)).elim
  have t16_19_20 : F.turn false x16 x19 x20 := by
    rcases turn_cases gp false p3.mf p4.mb p4.md ((p3.lfg.trans l17_18).trans p4.lab) p4.lbd with pos | bad
    · exact pos
    exact (clash63 avoid (show F.Path6 true x16 x19 x20 x21 x22 x23 from ⟨p3.mf,p4.mb,p4.md,p4.me,p4.mf,p4.mg,((p3.lfg.trans l17_18).trans p4.lab),p4.lbd,p4.lde,p4.lef,p4.lfg,bad,t19_20_21,t20_21_22,t21_22_23⟩) (show F.Path3 false x16 x17 x23 from ⟨p3.mf,p3.mg,p4.mg,p3.lfg,(((((l17_18.trans p4.lab).trans p4.lbd).trans p4.lde).trans p4.lef).trans p4.lfg),t16_17_23⟩)).elim
  have t15_19_20 : F.turn false x15 x19 x20 := by
    rcases turn_cases gp false p3.me p4.mb p4.md (((p3.lef.trans p3.lfg).trans l17_18).trans p4.lab) p4.lbd with pos | bad
    · exact pos
    exact ((join p3.me p3.mf p4.mb p4.md p3.lef ((p3.lfg.trans l17_18).trans p4.lab) p4.lbd t15_16_19 t16_19_20).2.flip bad).elim
  have t7_14_15 : F.turn false x7 x14 x15 := by
    rcases turn_cases gp false p2.me p3.md p3.me ((((((p2.lef.trans p2.lfg).trans l9_10).trans p5.lbd).trans p5.lde).trans p3.lab).trans p3.lbd) p3.lde with pos | bad
    · exact pos
    exact (clash54 avoid (show F.Path5 true x7 x14 x15 x16 x17 from ⟨p2.me,p3.md,p3.me,p3.mf,p3.mg,((((((p2.lef.trans p2.lfg).trans l9_10).trans p5.lbd).trans p5.lde).trans p3.lab).trans p3.lbd),p3.lde,p3.lef,p3.lfg,bad,t14_15_16,t15_16_17⟩) (show F.Path4 false x7 x8 x11 x17 from ⟨p2.me,p2.mf,p5.md,p3.mg,p2.lef,((p2.lfg.trans l9_10).trans p5.lbd),(((((p5.lde.trans p3.lab).trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg),t7_8_11,t8_11_17⟩)).elim
  have t7_15_16 : F.turn true x7 x15 x16 := by
    rcases turn_cases gp true p2.me p3.me p3.mf (((((((p2.lef.trans p2.lfg).trans l9_10).trans p5.lbd).trans p5.lde).trans p3.lab).trans p3.lbd).trans p3.lde) p3.lef with pos | bad
    · exact pos
    exact (clash6 avoid (show F.Path6 false x6 x7 x15 x16 x19 x20 from ⟨p2.md,p2.me,p3.me,p3.mf,p4.mb,p4.md,p2.lde,(((((((p2.lef.trans p2.lfg).trans l9_10).trans p5.lbd).trans p5.lde).trans p3.lab).trans p3.lbd).trans p3.lde),p3.lef,((p3.lfg.trans l17_18).trans p4.lab),p4.lbd,t6_7_15,bad,t15_16_19,t16_19_20⟩)).elim
  have t11_12_17 : F.turn true x11 x12 x17 := by
    rcases turn_cases gp true p5.md p5.me p3.mg p5.lde ((((p3.lab.trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg) with pos | bad
    · exact pos
    exact (clash54 avoid (show F.Path5 false x7 x8 x11 x12 x17 from ⟨p2.me,p2.mf,p5.md,p5.me,p3.mg,p2.lef,((p2.lfg.trans l9_10).trans p5.lbd),p5.lde,((((p3.lab.trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg),t7_8_11,t8_11_12,bad⟩) (show F.Path4 true x7 x15 x16 x17 from ⟨p2.me,p3.me,p3.mf,p3.mg,(((((((p2.lef.trans p2.lfg).trans l9_10).trans p5.lbd).trans p5.lde).trans p3.lab).trans p3.lbd).trans p3.lde),p3.lef,p3.lfg,t7_15_16,t15_16_17⟩)).elim
  have t14_15_19 : F.turn true x14 x15 x19 := by
    rcases turn_cases gp true p3.md p3.me p4.mb p3.lde (((p3.lef.trans p3.lfg).trans l17_18).trans p4.lab) with pos | bad
    · exact pos
    exact (clash6 avoid (show F.Path6 false x6 x7 x14 x15 x19 x20 from ⟨p2.md,p2.me,p3.md,p3.me,p4.mb,p4.md,p2.lde,((((((p2.lef.trans p2.lfg).trans l9_10).trans p5.lbd).trans p5.lde).trans p3.lab).trans p3.lbd),p3.lde,(((p3.lef.trans p3.lfg).trans l17_18).trans p4.lab),p4.lbd,t6_7_14,t7_14_15,bad,t15_19_20⟩)).elim
  have t12_17_19 : F.turn false x12 x17 x19 := by
    rcases turn_cases gp false p5.me p3.mg p4.mb ((((p3.lab.trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg) (l17_18.trans p4.lab) with pos | bad
    · exact pos
    exact (clash63 avoid (show F.Path6 true x0 x10 x11 x12 x17 x19 from ⟨p5.ma,p5.mb,p5.md,p5.me,p3.mg,p4.mb,p5.lab,p5.lbd,p5.lde,((((p3.lab.trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg),(l17_18.trans p4.lab),t0_10_11,t10_11_12,t11_12_17,bad⟩) (show F.Path3 false x0 x18 x19 from ⟨p5.ma,p5.mf,p4.mb,((((((p1.lab.trans p1.lbd).trans p1.lde).trans p1.lef).trans p1.lfg).trans p5.lde).trans p5.lef),p4.lab,t0_18_19⟩)).elim
  have t12_17_18 : F.turn true x12 x17 x18 := by
    rcases turn_cases gp true p5.me p3.mg p5.mf ((((p3.lab.trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg) l17_18 with pos | bad
    · exact pos
    exact (clash54 avoid (show F.Path5 true x12 x13 x14 x15 x19 from ⟨p5.me,p3.mb,p3.md,p3.me,p4.mb,p3.lab,p3.lbd,p3.lde,(((p3.lef.trans p3.lfg).trans l17_18).trans p4.lab),t12_13_14,t13_14_15,t14_15_19⟩) (show F.Path4 false x12 x17 x18 x19 from ⟨p5.me,p3.mg,p5.mf,p4.mb,((((p3.lab.trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg),l17_18,p4.lab,bad,t17_18_19⟩)).elim
  have t17_18_23 : F.turn false x17 x18 x23 := by
    rcases turn_cases gp false p3.mg p5.mf p4.mg l17_18 ((((p4.lab.trans p4.lbd).trans p4.lde).trans p4.lef).trans p4.lfg) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true x0 x10 x11 x12 x17 x18 x23 from ⟨p5.ma,p5.mb,p5.md,p5.me,p3.mg,p5.mf,p4.mg,p5.lab,p5.lbd,p5.lde,((((p3.lab.trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg),l17_18,((((p4.lab.trans p4.lbd).trans p4.lde).trans p4.lef).trans p4.lfg),t0_10_11,t10_11_12,t11_12_17,t12_17_18,bad⟩)).elim
  have t16_20_21 : F.turn false x16 x20 x21 := by
    rcases turn_cases gp false p3.mf p4.md p4.me (((p3.lfg.trans l17_18).trans p4.lab).trans p4.lbd) p4.lde with pos | bad
    · exact pos
    exact (clash54 avoid (show F.Path5 true x16 x20 x21 x22 x23 from ⟨p3.mf,p4.md,p4.me,p4.mf,p4.mg,(((p3.lfg.trans l17_18).trans p4.lab).trans p4.lbd),p4.lde,p4.lef,p4.lfg,bad,t20_21_22,t21_22_23⟩) (show F.Path4 false x16 x17 x18 x23 from ⟨p3.mf,p3.mg,p5.mf,p4.mg,p3.lfg,l17_18,((((p4.lab.trans p4.lbd).trans p4.lde).trans p4.lef).trans p4.lfg),t16_17_18,t17_18_23⟩)).elim
  have t17_19_20 : F.turn false x17 x19 x20 := by
    rcases turn_cases gp false p3.mg p4.mb p4.md (l17_18.trans p4.lab) p4.lbd with pos | bad
    · exact pos
    exact (clash63 avoid (show F.Path6 true x17 x19 x20 x21 x22 x23 from ⟨p3.mg,p4.mb,p4.md,p4.me,p4.mf,p4.mg,(l17_18.trans p4.lab),p4.lbd,p4.lde,p4.lef,p4.lfg,bad,t19_20_21,t20_21_22,t21_22_23⟩) (show F.Path3 false x17 x18 x23 from ⟨p3.mg,p5.mf,p4.mg,l17_18,((((p4.lab.trans p4.lbd).trans p4.lde).trans p4.lef).trans p4.lfg),t17_18_23⟩)).elim
  have t15_20_21 : F.turn false x15 x20 x21 := by
    rcases turn_cases gp false p3.me p4.md p4.me ((((p3.lef.trans p3.lfg).trans l17_18).trans p4.lab).trans p4.lbd) p4.lde with pos | bad
    · exact pos
    exact ((join p3.me p3.mf p4.md p4.me p3.lef (((p3.lfg.trans l17_18).trans p4.lab).trans p4.lbd) p4.lde t15_16_20 t16_20_21).2.flip bad).elim
  have t15_16_21 : F.turn false x15 x16 x21 := by
    rcases turn_cases gp false p3.me p3.mf p4.me p3.lef ((((p3.lfg.trans l17_18).trans p4.lab).trans p4.lbd).trans p4.lde) with pos | bad
    · exact pos
    exact ((join p3.me p3.mf p4.md p4.me p3.lef (((p3.lfg.trans l17_18).trans p4.lab).trans p4.lbd) p4.lde t15_16_20 t16_20_21).1.flip bad).elim
  have t14_15_20 : F.turn false x14 x15 x20 := by
    rcases turn_cases gp false p3.md p3.me p4.md p3.lde ((((p3.lef.trans p3.lfg).trans l17_18).trans p4.lab).trans p4.lbd) with pos | bad
    · exact pos
    exact (clash54 avoid (show F.Path5 true x12 x13 x14 x15 x20 from ⟨p5.me,p3.mb,p3.md,p3.me,p4.md,p3.lab,p3.lbd,p3.lde,((((p3.lef.trans p3.lfg).trans l17_18).trans p4.lab).trans p4.lbd),t12_13_14,t13_14_15,bad⟩) (show F.Path4 false x12 x17 x19 x20 from ⟨p5.me,p3.mg,p4.mb,p4.md,((((p3.lab.trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg),(l17_18.trans p4.lab),p4.lbd,t12_17_19,t17_19_20⟩)).elim
  exact clash6 avoid (show F.Path6 false x6 x7 x14 x15 x20 x21 from ⟨p2.md,p2.me,p3.md,p3.me,p4.md,p4.me,p2.lde,((((((p2.lef.trans p2.lfg).trans l9_10).trans p5.lbd).trans p5.lde).trans p3.lab).trans p3.lbd),p3.lde,((((p3.lef.trans p3.lfg).trans l17_18).trans p4.lab).trans p4.lbd),p4.lde,t6_7_14,t7_14_15,t14_15_20,t15_20_21⟩)

theorem trailing_late (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    {xX x1 x2 x3 x4 xp xq xu xv xw xA xB xR xS xT xd xe xf xg xh xi xj xk xl xm : ℝ}
    (p0 : F.Path6 true xX x1 x2 x3 x4 xA)
    (p1 : F.Path6 true xX x1 x2 x3 x4 xB)
    (p2 : F.Path6 true x4 xp xq xu xv xw)
    (p3 : F.Path6 true xR xi xj xk xl xm)
    (p4 : F.Path6 true xT xd xe xf xg xh)
    (p5 : F.Path5 true xX xA xB xR xS)
    (p6 : F.Path5 true xX xA xB xR xT)
    (p7 : F.Path5 true xX xA xB xS xT)
    (lw_A : xw < xA)
    (lk_T : xk < xT)
    (tR_S_T : F.turn false xR xS xT) : False := by
  have tX_A_B := p7.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) p7.lab p7.lbd
  have tA_B_R := p6.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p7.lbd p6.lde
  have tR_k_l := p3.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) ((p3.lab.trans p3.lbd).trans p3.lde) p3.lef
  have tk_l_m := p3.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) p3.lef p3.lfg
  have tB_R_k : F.turn false xB xR xk := by
    rcases turn_cases gp false p7.md p6.me p3.me p6.lde ((p3.lab.trans p3.lbd).trans p3.lde) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true xX xA xB xR xk xl xm from ⟨p7.ma,p7.mb,p7.md,p6.me,p3.me,p3.mf,p3.mg,p7.lab,p7.lbd,p6.lde,((p3.lab.trans p3.lbd).trans p3.lde),p3.lef,p3.lfg,tX_A_B,tA_B_R,bad,tR_k_l,tk_l_m⟩)).elim
  have tX_1_2 := p1.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) p1.lab p1.lbd
  have t1_2_3 := p1.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p1.lbd p1.lde
  have t2_3_4 := p1.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) p1.lde p1.lef
  have t4_v_w := p2.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) (((p2.lab.trans p2.lbd).trans p2.lde).trans p2.lef) p2.lfg
  have t3_4_v : F.turn false x3 x4 xv := by
    rcases turn_cases gp false p1.me p2.ma p2.mf p1.lef (((p2.lab.trans p2.lbd).trans p2.lde).trans p2.lef) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true xX x1 x2 x3 x4 xv xw from ⟨p7.ma,p1.mb,p1.md,p1.me,p2.ma,p2.mf,p2.mg,p1.lab,p1.lbd,p1.lde,p1.lef,(((p2.lab.trans p2.lbd).trans p2.lde).trans p2.lef),p2.lfg,tX_1_2,t1_2_3,t2_3_4,bad,t4_v_w⟩)).elim
  have t2_3_B := p1.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) p1.lde (p1.lef.trans p1.lfg)
  have tB_R_T := p6.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))) p6.lde p6.lef
  have t3_B_R : F.turn false x3 xB xR := by
    rcases turn_cases gp false p1.me p7.md p6.me (p1.lef.trans p1.lfg) p6.lde with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true xX x1 x2 x3 xB xR xT from ⟨p7.ma,p1.mb,p1.md,p1.me,p7.md,p6.me,p7.mf,p1.lab,p1.lbd,p1.lde,(p1.lef.trans p1.lfg),p6.lde,p6.lef,tX_1_2,t1_2_3,t2_3_B,bad,tB_R_T⟩)).elim
  have t3_4_A := p0.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) p1.lef p0.lfg
  have t4_A_B : F.turn false x4 xA xB := by
    rcases turn_cases gp false p2.ma p7.mb p7.md p0.lfg p7.lbd with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true xX x1 x2 x3 x4 xA xB from ⟨p7.ma,p1.mb,p1.md,p1.me,p2.ma,p7.mb,p7.md,p1.lab,p1.lbd,p1.lde,p1.lef,p0.lfg,p7.lbd,tX_1_2,t1_2_3,t2_3_4,t3_4_A,bad⟩)).elim
  have t4_A_R : F.turn false x4 xA xR := by
    rcases turn_cases gp false p2.ma p7.mb p6.me p0.lfg (p7.lbd.trans p6.lde) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true xX x1 x2 x3 x4 xA xR from ⟨p7.ma,p1.mb,p1.md,p1.me,p2.ma,p7.mb,p6.me,p1.lab,p1.lbd,p1.lde,p1.lef,p0.lfg,(p7.lbd.trans p6.lde),tX_1_2,t1_2_3,t2_3_4,t3_4_A,bad⟩)).elim
  have t3_4_B := p1.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) p1.lef p1.lfg
  have t4_B_m : F.turn false x4 xB xm := by
    rcases turn_cases gp false p2.ma p7.md p3.mg p1.lfg (((((p6.lde.trans p3.lab).trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true xX x1 x2 x3 x4 xB xm from ⟨p7.ma,p1.mb,p1.md,p1.me,p2.ma,p7.md,p3.mg,p1.lab,p1.lbd,p1.lde,p1.lef,p1.lfg,(((((p6.lde.trans p3.lab).trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg),tX_1_2,t1_2_3,t2_3_4,t3_4_B,bad⟩)).elim
  have tX_A_R := p6.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p7.lab (p7.lbd.trans p6.lde)
  have tR_j_k := p3.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) (p3.lab.trans p3.lbd) p3.lde
  have tj_k_l := p3.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) p3.lde p3.lef
  have tA_R_j : F.turn false xA xR xj := by
    rcases turn_cases gp false p7.mb p6.me p3.md (p7.lbd.trans p6.lde) (p3.lab.trans p3.lbd) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true xX xA xR xj xk xl xm from ⟨p7.ma,p7.mb,p6.me,p3.md,p3.me,p3.mf,p3.mg,p7.lab,(p7.lbd.trans p6.lde),(p3.lab.trans p3.lbd),p3.lde,p3.lef,p3.lfg,tX_A_R,bad,tR_j_k,tj_k_l,tk_l_m⟩)).elim
  have tT_d_e := p4.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) p4.lab p4.lbd
  have td_e_f := p4.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p4.lbd p4.lde
  have te_f_g := p4.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) p4.lde p4.lef
  have tf_g_h := p4.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) p4.lef p4.lfg
  have tS_T_d : F.turn false xS xT xd := by
    rcases turn_cases gp false p7.me p7.mf p4.mb p7.lef p4.lab with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true xS xT xd xe xf xg xh from ⟨p7.me,p7.mf,p4.mb,p4.md,p4.me,p4.mf,p4.mg,p7.lef,p4.lab,p4.lbd,p4.lde,p4.lef,p4.lfg,bad,tT_d_e,td_e_f,te_f_g,tf_g_h⟩)).elim
  have tA_B_S := p7.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p7.lbd p7.lde
  have tB_S_T := p7.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))) p7.lde p7.lef
  have tT_g_h := p4.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) (((p4.lab.trans p4.lbd).trans p4.lde).trans p4.lef) p4.lfg
  have tS_T_g : F.turn false xS xT xg := by
    rcases turn_cases gp false p7.me p7.mf p4.mf p7.lef (((p4.lab.trans p4.lbd).trans p4.lde).trans p4.lef) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true xX xA xB xS xT xg xh from ⟨p7.ma,p7.mb,p7.md,p7.me,p7.mf,p4.mf,p4.mg,p7.lab,p7.lbd,p7.lde,p7.lef,(((p4.lab.trans p4.lbd).trans p4.lde).trans p4.lef),p4.lfg,tX_A_B,tA_B_S,tB_S_T,bad,tT_g_h⟩)).elim
  have t3_v_B : F.turn true x3 xv xB := by
    rcases turn_cases gp true p1.me p2.mf p7.md ((((p1.lef.trans p2.lab).trans p2.lbd).trans p2.lde).trans p2.lef) ((p2.lfg.trans lw_A).trans p7.lbd) with pos | bad
    · exact pos
    exact ((skip_right p1.me p2.ma p2.mf p7.md p1.lef (((p2.lab.trans p2.lbd).trans p2.lde).trans p2.lef) ((p2.lfg.trans lw_A).trans p7.lbd) t3_4_v bad).flip t3_4_B).elim
  have t4_v_B : F.turn true x4 xv xB := by
    rcases turn_cases gp true p2.ma p2.mf p7.md (((p2.lab.trans p2.lbd).trans p2.lde).trans p2.lef) ((p2.lfg.trans lw_A).trans p7.lbd) with pos | bad
    · exact pos
    exact ((join p1.me p2.ma p2.mf p7.md p1.lef (((p2.lab.trans p2.lbd).trans p2.lde).trans p2.lef) ((p2.lfg.trans lw_A).trans p7.lbd) t3_4_v bad).1.flip t3_4_B).elim
  have tv_B_R : F.turn false xv xB xR := by
    rcases turn_cases gp false p2.mf p7.md p6.me ((p2.lfg.trans lw_A).trans p7.lbd) p6.lde with pos | bad
    · exact pos
    exact ((join p1.me p2.mf p7.md p6.me ((((p1.lef.trans p2.lab).trans p2.lbd).trans p2.lde).trans p2.lef) ((p2.lfg.trans lw_A).trans p7.lbd) p6.lde t3_v_B bad).2.flip t3_B_R).elim
  have tv_B_m : F.turn false xv xB xm := by
    rcases turn_cases gp false p2.mf p7.md p3.mg ((p2.lfg.trans lw_A).trans p7.lbd) (((((p6.lde.trans p3.lab).trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg) with pos | bad
    · exact pos
    exact ((join p2.ma p2.mf p7.md p3.mg (((p2.lab.trans p2.lbd).trans p2.lde).trans p2.lef) ((p2.lfg.trans lw_A).trans p7.lbd) (((((p6.lde.trans p3.lab).trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg) t4_v_B bad).2.flip t4_B_m).elim
  have t4_p_q := p2.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) p2.lab p2.lbd
  have tp_q_u := p2.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p2.lbd p2.lde
  have tq_u_j : F.turn false xq xu xj := by
    rcases turn_cases gp false p2.md p2.me p3.md p2.lde ((((((p2.lef.trans p2.lfg).trans lw_A).trans p7.lbd).trans p6.lde).trans p3.lab).trans p3.lbd) with pos | bad
    · exact pos
    exact (clash54 avoid (show F.Path5 true x4 xp xq xu xj from ⟨p2.ma,p2.mb,p2.md,p2.me,p3.md,p2.lab,p2.lbd,p2.lde,((((((p2.lef.trans p2.lfg).trans lw_A).trans p7.lbd).trans p6.lde).trans p3.lab).trans p3.lbd),t4_p_q,tp_q_u,bad⟩) (show F.Path4 false x4 xA xR xj from ⟨p2.ma,p7.mb,p6.me,p3.md,p0.lfg,(p7.lbd.trans p6.lde),(p3.lab.trans p3.lbd),t4_A_R,tA_R_j⟩)).elim
  have tq_u_v := p2.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) p2.lde p2.lef
  have tu_v_B : F.turn false xu xv xB := by
    rcases turn_cases gp false p2.me p2.mf p7.md p2.lef ((p2.lfg.trans lw_A).trans p7.lbd) with pos | bad
    · exact pos
    exact (clash63 avoid (show F.Path6 true x4 xp xq xu xv xB from ⟨p2.ma,p2.mb,p2.md,p2.me,p2.mf,p7.md,p2.lab,p2.lbd,p2.lde,p2.lef,((p2.lfg.trans lw_A).trans p7.lbd),t4_p_q,tp_q_u,tq_u_v,bad⟩) (show F.Path3 false x4 xA xB from ⟨p2.ma,p7.mb,p7.md,p0.lfg,p7.lbd,t4_A_B⟩)).elim
  have tR_d_e : F.turn false xR xd xe := by
    rcases turn_cases gp false p6.me p4.mb p4.md (p6.lef.trans p4.lab) p4.lbd with pos | bad
    · exact pos
    exact (clash54 avoid (show F.Path5 true xR xd xe xf xg from ⟨p6.me,p4.mb,p4.md,p4.me,p4.mf,(p6.lef.trans p4.lab),p4.lbd,p4.lde,p4.lef,bad,td_e_f,te_f_g⟩) (show F.Path4 false xR xS xT xg from ⟨p6.me,p7.me,p7.mf,p4.mf,p5.lef,p7.lef,(((p4.lab.trans p4.lbd).trans p4.lde).trans p4.lef),tR_S_T,tS_T_g⟩)).elim
  have tR_i_j := p3.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) p3.lab p3.lbd
  have ti_j_k := p3.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p3.lbd p3.lde
  have tj_k_d : F.turn false xj xk xd := by
    rcases turn_cases gp false p3.md p3.me p4.mb p3.lde (lk_T.trans p4.lab) with pos | bad
    · exact pos
    exact (clash54 avoid (show F.Path5 true xR xi xj xk xd from ⟨p6.me,p3.mb,p3.md,p3.me,p4.mb,p3.lab,p3.lbd,p3.lde,(lk_T.trans p4.lab),tR_i_j,ti_j_k,bad⟩) (show F.Path4 false xR xS xT xd from ⟨p6.me,p7.me,p7.mf,p4.mb,p5.lef,p7.lef,p4.lab,tR_S_T,tS_T_d⟩)).elim
  have tu_j_k : F.turn false xu xj xk := by
    rcases turn_cases gp false p2.me p3.md p3.me ((((((p2.lef.trans p2.lfg).trans lw_A).trans p7.lbd).trans p6.lde).trans p3.lab).trans p3.lbd) p3.lde with pos | bad
    · exact pos
    exact (clash54 avoid (show F.Path5 true xu xj xk xl xm from ⟨p2.me,p3.md,p3.me,p3.mf,p3.mg,((((((p2.lef.trans p2.lfg).trans lw_A).trans p7.lbd).trans p6.lde).trans p3.lab).trans p3.lbd),p3.lde,p3.lef,p3.lfg,bad,tj_k_l,tk_l_m⟩) (show F.Path4 false xu xv xB xm from ⟨p2.me,p2.mf,p7.md,p3.mg,p2.lef,((p2.lfg.trans lw_A).trans p7.lbd),(((((p6.lde.trans p3.lab).trans p3.lbd).trans p3.lde).trans p3.lef).trans p3.lfg),tu_v_B,tv_B_m⟩)).elim
  have tR_k_d : F.turn true xR xk xd := by
    rcases turn_cases gp true p6.me p3.me p4.mb ((p3.lab.trans p3.lbd).trans p3.lde) (lk_T.trans p4.lab) with pos | bad
    · exact pos
    exact (clash6 avoid (show F.Path6 false xu xv xB xR xk xd from ⟨p2.me,p2.mf,p7.md,p6.me,p3.me,p4.mb,p2.lef,((p2.lfg.trans lw_A).trans p7.lbd),p6.lde,((p3.lab.trans p3.lbd).trans p3.lde),(lk_T.trans p4.lab),tu_v_B,tv_B_R,tB_R_k,bad⟩)).elim
  have tk_d_e : F.turn false xk xd xe := by
    rcases turn_cases gp false p3.me p4.mb p4.md (lk_T.trans p4.lab) p4.lbd with pos | bad
    · exact pos
    exact ((join p6.me p3.me p4.mb p4.md ((p3.lab.trans p3.lbd).trans p3.lde) (lk_T.trans p4.lab) p4.lbd tR_k_d bad).2.flip tR_d_e).elim
  exact clash6 avoid (show F.Path6 false xq xu xj xk xd xe from ⟨p2.md,p2.me,p3.md,p3.me,p4.mb,p4.md,p2.lde,((((((p2.lef.trans p2.lfg).trans lw_A).trans p7.lbd).trans p6.lde).trans p3.lab).trans p3.lbd),p3.lde,(lk_T.trans p4.lab),p4.lbd,tq_u_j,tu_j_k,tj_k_d,tk_d_e⟩)

theorem trailing_early (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    {xX x1 x2 x3 x4 xp xq xu xv xw xA xB xR xS xT xd xe xf xg xh xi xj xk xl xm : ℝ}
    (_p0 : F.Path6 true xX x1 x2 x3 x4 xA)
    (_p1 : F.Path6 true xX x1 x2 x3 x4 xB)
    (_p2 : F.Path6 true x4 xp xq xu xv xw)
    (p3 : F.Path6 true xR xi xj xk xl xm)
    (_p4 : F.Path6 true xT xd xe xf xg xh)
    (p5 : F.Path5 true xX xA xB xR xS)
    (p6 : F.Path5 true xX xA xB xR xT)
    (p7 : F.Path5 true xX xA xB xS xT)
    (_lw_A : xw < xA)
    (lT_k : xT < xk)
    (tR_S_T : F.turn false xR xS xT) : False := by
  have tX_A_B := p7.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) p7.lab p7.lbd
  have tA_B_R := p6.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p7.lbd p6.lde
  have tR_k_l := p3.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) (p6.lef.trans lT_k) p3.lef
  have tk_l_m := p3.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))) p3.lef p3.lfg
  have tB_R_k : F.turn false xB xR xk := by
    rcases turn_cases gp false p7.md p6.me p3.me p6.lde (p6.lef.trans lT_k) with pos | bad
    · exact pos
    exact (clash7 avoid (show F.Path7 true xX xA xB xR xk xl xm from ⟨p7.ma,p7.mb,p7.md,p6.me,p3.me,p3.mf,p3.mg,p7.lab,p7.lbd,p6.lde,(p6.lef.trans lT_k),p3.lef,p3.lfg,tX_A_B,tA_B_R,bad,tR_k_l,tk_l_m⟩)).elim
  have tR_i_j := p3.chain _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) p3.lab p3.lbd
  have ti_j_k := p3.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p3.lbd p3.lde
  have tj_k_l := p3.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))) p3.lde p3.lef
  have tS_T_l : F.turn true xS xT xl := by
    rcases turn_cases gp true p7.me p7.mf p3.mf p7.lef (lT_k.trans p3.lef) with pos | bad
    · exact pos
    exact (clash54 avoid (show F.Path5 true xR xi xj xk xl from ⟨p6.me,p3.mb,p3.md,p3.me,p3.mf,p3.lab,p3.lbd,p3.lde,p3.lef,tR_i_j,ti_j_k,tj_k_l⟩) (show F.Path4 false xR xS xT xl from ⟨p6.me,p7.me,p7.mf,p3.mf,p5.lef,p7.lef,(lT_k.trans p3.lef),tR_S_T,bad⟩)).elim
  have tB_R_T := p6.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))) p6.lde p6.lef
  have tB_T_k : F.turn false xB xT xk := by
    rcases turn_cases gp false p7.md p7.mf p3.me (p6.lde.trans p6.lef) lT_k with pos | bad
    · exact pos
    exact ((skip_right p7.md p6.me p7.mf p3.me p6.lde p6.lef lT_k tB_R_T bad).flip tB_R_k).elim
  have tB_S_T := p7.chain _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))) p7.lde p7.lef
  have tB_T_l : F.turn true xB xT xl := by
    rcases turn_cases gp true p7.md p7.mf p3.mf (p6.lde.trans p6.lef) (lT_k.trans p3.lef) with pos | bad
    · exact pos
    exact ((join p7.md p7.me p7.mf p3.mf p7.lde p7.lef (lT_k.trans p3.lef) tB_S_T tS_T_l).2.flip bad).elim
  have tT_k_l : F.turn true xT xk xl := by
    rcases turn_cases gp true p7.mf p3.me p3.mf lT_k p3.lef with pos | bad
    · exact pos
    exact ((join p7.md p7.mf p3.me p3.mf (p6.lde.trans p6.lef) lT_k p3.lef tB_T_k bad).1.flip tB_T_l).elim
  have tT_l_m : F.turn true xT xl xm := by
    rcases turn_cases gp true p7.mf p3.mf p3.mg (lT_k.trans p3.lef) p3.lfg with pos | bad
    · exact pos
    exact ((join p7.mf p3.me p3.mf p3.mg lT_k p3.lef p3.lfg tT_k_l tk_l_m).2.flip bad).elim
  have tA_B_S := p7.chain _ (mem_insert_of_mem (mem_insert_self _ _)) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) p7.lbd p7.lde
  exact clash7 avoid (show F.Path7 true xX xA xB xS xT xl xm from ⟨p7.ma,p7.mb,p7.md,p7.me,p7.mf,p3.mf,p3.mg,p7.lab,p7.lbd,p7.lde,p7.lef,(lT_k.trans p3.lef),p3.lfg,tX_A_B,tA_B_S,tB_S_T,tS_T_l,tT_l_m⟩)

end ES7.Frame
