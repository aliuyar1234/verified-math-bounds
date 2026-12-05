import Dobrowolski.Certificates.Profile

namespace Dobrowolski.Certificates.Middle

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def profile0 : PrimeProfile := ⟨32,[(5,2), (7,3), (11,5), (13,6), (17,6), (19,6), (23,5), (29,4), (31,3), (37,2), (41,1), (43,1)]⟩
def stats0 : PrimeProfile.Stats := ⟨76,894,1226,9291⟩
theorem profile_check0 : profile0.checks stats0 := by decide +kernel

def profile8 : PrimeProfile := ⟨96,[(5,3), (7,6), (11,10), (13,12), (17,13), (19,14), (23,14), (29,14), (31,14), (37,13), (41,13), (43,12), (47,11), (53,10), (59,8), (61,7), (67,6), (71,4), (73,4), (79,2), (83,1)]⟩
def stats8 : PrimeProfile.Stats := ⟨287,6763,11347,152379⟩
theorem profile_check8 : profile8.checks stats8 := by decide +kernel

def profile16 : PrimeProfile := ⟨384,[(5,9), (7,19), (11,33), (13,37), (17,44), (19,46), (23,49), (29,51), (31,52), (37,52), (41,51), (43,51), (47,49), (53,47), (59,44), (61,43), (67,39), (71,37), (73,36), (79,32), (83,29), (89,24), (97,18), (101,16), (103,14), (107,11), (109,10), (113,7)]⟩
def stats16 : PrimeProfile.Stats := ⟨1334,46268,186088,3384476⟩
theorem profile_check16 : profile16.checks stats16 := by decide +kernel

def profile24 : PrimeProfile := ⟨512,[(5,10), (7,22), (11,38), (13,44), (17,52), (19,55), (23,59), (29,63), (31,64), (37,65), (41,66), (43,65), (47,64), (53,63), (59,61), (61,60), (67,58), (71,55), (73,54), (79,50), (83,48), (89,44), (97,39), (101,36), (103,34), (107,32), (109,30), (113,28), (127,16), (131,14), (137,9), (139,8)]⟩
def stats24 : PrimeProfile.Stats := ⟨1918,80888,334898,7045061⟩
theorem profile_check24 : profile24.checks stats24 := by decide +kernel

def profile32 : PrimeProfile := ⟨192,[(5,3), (7,7), (11,12), (13,14), (17,17), (19,18), (23,20), (29,21), (31,22), (37,22), (41,23), (43,23), (47,23), (53,23), (59,22), (61,22), (67,22), (71,21), (73,21), (79,20), (83,20), (89,19), (97,18), (101,17), (103,17), (107,16), (109,16), (113,15), (127,12), (131,11), (137,10), (139,10), (149,8), (151,7), (157,6), (163,5), (167,4), (173,3), (179,2), (181,1)]⟩
def stats32 : PrimeProfile.Stats := ⟨785,41889,47603,1184208⟩
theorem profile_check32 : profile32.checks stats32 := by decide +kernel

end Dobrowolski.Certificates.Middle
