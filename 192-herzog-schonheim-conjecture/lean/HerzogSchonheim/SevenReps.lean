module

public import HerzogSchonheim.SevenCatalog

/-! # Representatives at the sixteen required orders -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

def repr1 : Rows := [[0]]

def repr2 : Rows := [[3,0]]

def repr3 : Rows := [[2,1,0],[122,73,0]]

def repr4 : Rows := [[11,8,3,0],[63,60,3,0],[71,68,3,0]]

def repr5 : Rows := [[48,45,32,16,0]]

def repr6 : Rows := [[14,13,12,2,1,0],[374,373,372,2,1,0],[134,122,73,61,12,0]]

def repr7 : Rows := [[2160,2100,1728,1305,872,436,0]]

def repr8 : Rows := [[71,68,63,60,11,8,3,0]]

def repr9 : Rows := [[122,121,120,74,73,72,2,1,0]]

def repr10 : Rows := [[59,48,45,43,32,27,16,14,11,0]]

def repr12 : Rows := [[374,373,372,362,361,360,14,13,12,2,1,0],[1214,1213,1212,842,841,840,374,373,372,2,1,0],[1202,1201,1200,854,853,852,374,373,372,2,1,0],[11,10,9,8,7,6,5,4,3,2,1,0],[729,727,724,722,430,426,425,421,11,8,3,0],[730,726,725,721,429,427,424,422,11,8,3,0],[351,348,291,288,215,212,155,152,63,60,3,0]]

def repr18 : Rows := [[134,133,132,122,121,120,74,73,72,62,61,60,14,13,12,2,1,0]]

def repr20 : Rows := [[414,413,401,397,394,385,382,378,366,365,59,48,45,43,32,27,16,14,11,0]]

def repr21 : Rows := [[2346,2253,2160,2100,1974,1820,1760,1728,1541,1324,1305,1105,1045,952,872,622,516,436,186,93,0]]

def repr24 : Rows := [[1214,1213,1212,1202,1201,1200,854,853,852,842,841,840,374,373,372,362,361,360,14,13,12,2,1,0],[71,70,69,68,67,66,65,64,63,62,61,60,11,10,9,8,7,6,5,4,3,2,1,0],[789,787,784,782,729,727,724,722,430,426,425,421,370,366,365,361,71,68,63,60,11,8,3,0],[790,786,785,781,730,726,725,721,429,427,424,422,369,367,364,362,71,68,63,60,11,8,3,0],[359,356,351,348,299,296,291,288,215,212,207,204,155,152,147,144,71,68,63,60,11,8,3,0]]

def repr36 : Rows := [[359,358,357,347,346,345,299,298,297,287,286,285,239,238,237,227,226,225,134,133,132,122,121,120,74,73,72,62,61,60,14,13,12,2,1,0],[1214,1213,1212,1142,1141,1140,1094,1093,1092,842,841,840,794,793,792,722,721,720,494,493,492,422,421,420,374,373,372,122,121,120,74,73,72,2,1,0]]

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem form1 : formed 1 repr1 := by decide +kernel
theorem form2 : formed 2 repr2 := by decide +kernel
theorem form3 : formed 3 repr3 := by decide +kernel
theorem form4 : formed 4 repr4 := by decide +kernel
theorem form5 : formed 5 repr5 := by decide +kernel
theorem form6 : formed 6 repr6 := by decide +kernel
theorem form7 : formed 7 repr7 := by decide +kernel
theorem form8 : formed 8 repr8 := by decide +kernel
theorem form9 : formed 9 repr9 := by decide +kernel
theorem form10 : formed 10 repr10 := by decide +kernel
theorem form12 : formed 12 repr12 := by decide +kernel
theorem form18 : formed 18 repr18 := by decide +kernel
theorem form20 : formed 20 repr20 := by decide +kernel
theorem form21 : formed 21 repr21 := by decide +kernel
theorem form24 : formed 24 repr24 := by decide +kernel
theorem form36 : formed 36 repr36 := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
