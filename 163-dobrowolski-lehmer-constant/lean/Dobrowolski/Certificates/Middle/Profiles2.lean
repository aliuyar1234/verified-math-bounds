import Dobrowolski.Certificates.Profile

namespace Dobrowolski.Certificates.Middle

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def profile2 : PrimeProfile := ⟨16,[(5,1), (7,2), (11,3), (13,3), (17,3), (19,3), (23,3), (29,2), (31,2), (37,1), (41,1)]⟩
def stats2 : PrimeProfile.Stats := ⟨40,482,316,2518⟩
theorem profile_check2 : profile2.checks stats2 := by decide +kernel

def profile10 : PrimeProfile := ⟨64,[(5,2), (7,4), (11,7), (13,7), (17,8), (19,9), (23,9), (29,9), (31,9), (37,9), (41,9), (43,8), (47,8), (53,7), (59,6), (61,6), (67,5), (71,4), (73,4), (79,3), (83,2), (89,1)]⟩
def stats10 : PrimeProfile.Stats := ⟨200,5240,5084,74526⟩
theorem profile_check10 : profile10.checks stats10 := by decide +kernel

def profile18 : PrimeProfile := ⟨384,[(5,8), (7,18), (11,31), (13,36), (17,42), (19,44), (23,47), (29,50), (31,50), (37,51), (41,50), (43,50), (47,49), (53,47), (59,45), (61,44), (67,41), (71,39), (73,38), (79,34), (83,32), (89,28), (97,23), (101,21), (103,19), (107,16), (109,15), (113,12), (127,3), (131,1)]⟩
def stats18 : PrimeProfile.Stats := ⟨1368,50858,186758,3575281⟩
theorem profile_check18 : profile18.checks stats18 := by decide +kernel

def profile26 : PrimeProfile := ⟨384,[(5,7), (7,16), (11,28), (13,32), (17,38), (19,40), (23,44), (29,46), (31,47), (37,48), (41,48), (43,48), (47,48), (53,47), (59,46), (61,45), (67,43), (71,42), (73,41), (79,39), (83,37), (89,34), (97,30), (101,28), (103,27), (107,26), (109,24), (113,22), (127,15), (131,13), (137,9), (139,8), (149,3), (151,2)]⟩
def stats26 : PrimeProfile.Stats := ⟨1455,63617,188481,4064816⟩
theorem profile_check26 : profile26.checks stats26 := by decide +kernel

def profile34 : PrimeProfile := ⟨64,[(5,1), (7,2), (11,4), (13,4), (17,5), (19,6), (23,6), (29,7), (31,7), (37,7), (41,7), (43,7), (47,7), (53,7), (59,7), (61,7), (67,7), (71,7), (73,7), (79,7), (83,7), (89,6), (97,6), (101,6), (103,6), (107,6), (109,6), (113,6), (127,5), (131,5), (137,4), (139,4), (149,4), (151,4), (157,3), (163,3), (167,3), (173,2), (179,2), (181,2), (191,1), (193,1), (197,1), (199,1)]⟩
def stats34 : PrimeProfile.Stats := ⟨277,17149,5325,147053⟩
theorem profile_check34 : profile34.checks stats34 := by decide +kernel

end Dobrowolski.Certificates.Middle
