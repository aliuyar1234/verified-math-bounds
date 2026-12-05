import DiffBases.PrunedKernelData
import DiffBases.OverlapKernelData
import DiffBases.SupportKernelData

namespace DiffBases.KernelGrid.Data

abbrev Entry := Polynomial × List IntervalCheck

def overlapFamily : List Entry := [
  (overlap1,overlap1Intervals), (overlap2,overlap2Intervals), (overlap3,overlap3Intervals),
  (overlap4,overlap4Intervals), (overlap5,overlap5Intervals), (overlap6,overlap6Intervals)]

def overlapAt (j : Fin 6) : Entry := overlapFamily[j.val]'(by simpa only [show overlapFamily.length = 6 by decide] using j.isLt)

def supportFamily : List Entry := [
  (support00,support00Intervals), (support01,support01Intervals), (support02,support02Intervals),
  (support03,support03Intervals), (support04,support04Intervals), (support05,support05Intervals),
  (support06,support06Intervals), (support07,support07Intervals), (support08,support08Intervals),
  (support09,support09Intervals), (support10,support10Intervals), (support11,support11Intervals),
  (support12,support12Intervals), (support13,support13Intervals), (support14,support14Intervals),
  (support15,support15Intervals), (support16,support16Intervals), (support17,support17Intervals),
  (support18,support18Intervals), (support19,support19Intervals), (support20,support20Intervals),
  (support21,support21Intervals), (support22,support22Intervals), (support23,support23Intervals),
  (support24,support24Intervals)]

def supportAt (j : Fin 25) : Entry := supportFamily[j.val]'(by simpa only [show supportFamily.length = 25 by decide] using j.isLt)

end DiffBases.KernelGrid.Data
