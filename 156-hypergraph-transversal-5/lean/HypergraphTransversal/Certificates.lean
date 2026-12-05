import HypergraphTransversal.CertificateCheck
namespace HypergraphTransversal.Profiles

def elementary4 : Row := ⟨5,4,14,105,37,4⟩
theorem elementary4_certificate : elementary4.certificate 30 9 := by
  apply CertificateCheck.certificate_of_checks _ _ _ [(1,0),(2,0),(3,0),(4,4),(5,8)]
  all_goals decide +kernel

def elementary5 : Row := ⟨5,5,18,1995,763,60⟩
theorem elementary5_certificate : elementary5.certificate 58 1269 := by
  apply CertificateCheck.certificate_of_checks _ _ _ [(1,0),(2,7),(3,2),(4,0),(5,14)]
  all_goals decide +kernel

def five5 : Row := ⟨5,5,18,18525,6983,561⟩
theorem five5_certificate : five5.certificate 58 10044 := by
  apply CertificateCheck.certificate_of_checks _ _ _ [(1,0),(2,7),(3,2),(4,0),(5,14)]
  all_goals decide +kernel

def six5 : Row := ⟨6,5,22,2961,926,80⟩
theorem six5_certificate : six5.certificate 281 2926 := by
  apply CertificateCheck.certificate_of_checks _ _ _ [(1,0),(2,0),(3,0),(4,0),(5,4),(6,15)]
  all_goals decide +kernel

def six6 : Row := ⟨6,6,27,168777,56452,3670⟩
theorem six6_certificate : six6.certificate 576 12594 := by
  apply CertificateCheck.certificate_of_checks _ _ _ [(1,0),(2,9),(3,4),(4,0),(5,0),(6,22)]
  all_goals decide +kernel
end HypergraphTransversal.Profiles
