import Dobrowolski.Certificates.Profile

namespace Dobrowolski.Certificates.Middle

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def profile1 : PrimeProfile := ⟨24,[(5,1), (7,3), (11,4), (13,4), (17,4), (19,4), (23,4), (29,3), (31,3), (37,2), (41,1)]⟩
def stats1 : PrimeProfile.Stats := ⟨57,677,689,5248⟩
theorem profile_check1 : profile1.checks stats1 := by decide +kernel

def profile9 : PrimeProfile := ⟨64,[(5,2), (7,4), (11,7), (13,8), (17,9), (19,9), (23,10), (29,10), (31,10), (37,9), (41,8), (43,8), (47,8), (53,7), (59,6), (61,5), (67,4), (71,3), (73,3), (79,2), (83,1)]⟩
def stats9 : PrimeProfile.Stats := ⟨197,4789,5113,71159⟩
theorem profile_check9 : profile9.checks stats9 := by decide +kernel

def profile17 : PrimeProfile := ⟨192,[(5,4), (7,9), (11,16), (13,18), (17,22), (19,23), (23,24), (29,26), (31,26), (37,26), (41,26), (43,25), (47,25), (53,23), (59,22), (61,22), (67,20), (71,19), (73,18), (79,16), (83,15), (89,13), (97,10), (101,9), (103,8), (107,6), (109,6), (113,4)]⟩
def stats17 : PrimeProfile.Stats := ⟨673,23865,46649,862577⟩
theorem profile_check17 : profile17.checks stats17 := by decide +kernel

def profile25 : PrimeProfile := ⟨384,[(5,7), (7,16), (11,28), (13,32), (17,38), (19,40), (23,44), (29,47), (31,48), (37,49), (41,49), (43,49), (47,48), (53,47), (59,46), (61,45), (67,43), (71,42), (73,41), (79,38), (83,36), (89,34), (97,30), (101,28), (103,27), (107,25), (109,24), (113,21), (127,14), (131,12), (137,8), (139,7), (149,2), (151,1)]⟩
def stats25 : PrimeProfile.Stats := ⟨1450,62582,188622,4032377⟩
theorem profile_check25 : profile25.checks stats25 := by decide +kernel

def profile33 : PrimeProfile := ⟨96,[(5,1), (7,3), (11,6), (13,7), (17,8), (19,9), (23,9), (29,10), (31,10), (37,11), (41,11), (43,11), (47,11), (53,11), (59,11), (61,11), (67,11), (71,11), (73,11), (79,10), (83,10), (89,10), (97,9), (101,9), (103,9), (107,8), (109,8), (113,8), (127,7), (131,6), (137,6), (139,6), (149,5), (151,4), (157,4), (163,3), (167,3), (173,2), (179,2), (181,2), (191,1)]⟩
def stats33 : PrimeProfile.Stats := ⟨401,22871,11927,310038⟩
theorem profile_check33 : profile33.checks stats33 := by decide +kernel

end Dobrowolski.Certificates.Middle
