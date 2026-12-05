import Dobrowolski.Certificates.Profile

namespace Dobrowolski.Certificates.Middle

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def profile3 : PrimeProfile := ⟨16,[(5,1), (7,1), (11,2), (13,2), (17,3), (19,3), (23,3), (29,2), (31,2), (37,2), (41,1), (43,1), (47,1)]⟩
def stats3 : PrimeProfile.Stats := ⟨40,578,308,2741⟩
theorem profile_check3 : profile3.checks stats3 := by decide +kernel

def profile11 : PrimeProfile := ⟨128,[(5,4), (7,8), (11,12), (13,14), (17,16), (19,17), (23,18), (29,18), (31,18), (37,18), (41,17), (43,17), (47,16), (53,15), (59,13), (61,13), (67,11), (71,10), (73,9), (79,7), (83,6), (89,4), (97,2)]⟩
def stats11 : PrimeProfile.Stats := ⟨411,11513,20449,316161⟩
theorem profile_check11 : profile11.checks stats11 := by decide +kernel

def profile19 : PrimeProfile := ⟨256,[(5,5), (7,12), (11,20), (13,24), (17,28), (19,29), (23,31), (29,33), (31,33), (37,34), (41,34), (43,33), (47,33), (53,32), (59,30), (61,30), (67,28), (71,26), (73,26), (79,24), (83,22), (89,20), (97,16), (101,14), (103,14), (107,12), (109,11), (113,9), (127,3), (131,2)]⟩
def stats19 : PrimeProfile.Stats := ⟨924,35208,83362,1628552⟩
theorem profile_check19 : profile19.checks stats19 := by decide +kernel

def profile27 : PrimeProfile := ⟨512,[(5,9), (7,21), (11,37), (13,42), (17,50), (19,53), (23,58), (29,62), (31,62), (37,64), (41,64), (43,64), (47,64), (53,62), (59,61), (61,60), (67,58), (71,56), (73,55), (79,52), (83,50), (89,46), (97,42), (101,39), (103,38), (107,35), (109,34), (113,31), (127,22), (131,18), (137,14), (139,13), (149,6), (151,5), (157,1)]⟩
def stats27 : PrimeProfile.Stats := ⟨1960,87658,335860,7369692⟩
theorem profile_check27 : profile27.checks stats27 := by decide +kernel

def profile35 : PrimeProfile := ⟨192,[(5,2), (7,5), (11,10), (13,12), (17,14), (19,15), (23,17), (29,19), (31,19), (37,20), (41,20), (43,21), (47,21), (53,21), (59,21), (61,21), (67,21), (71,21), (73,21), (79,20), (83,20), (89,20), (97,19), (101,19), (103,18), (107,18), (109,18), (113,17), (127,16), (131,15), (137,14), (139,14), (149,13), (151,13), (157,12), (163,11), (167,10), (173,9), (179,8), (181,8), (191,7), (193,6), (197,6), (199,6), (211,4), (223,2), (227,1), (229,1), (233,1)]⟩
def stats35 : PrimeProfile.Stats := ⟨859,58911,48045,1419010⟩
theorem profile_check35 : profile35.checks stats35 := by decide +kernel

end Dobrowolski.Certificates.Middle
