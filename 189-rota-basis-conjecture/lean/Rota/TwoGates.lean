import Rota.Fifteen

/- Gate meanings for two-defects.z. The indices of omitted true
   premises are interpreted via the marked independent sets. -/
namespace Rota.Fifteen.Two
def g4866 (I : Test) : Prop := ¬ I 94 ∨ ¬ I 62
def g4867 (I : Test) : Prop := I 62 ∨ I 94
def g4868 (I : Test) : Prop := ¬ I 158 ∨ g4866 I
def g4869 (I : Test) : Prop := ¬ g4867 I ∨ ¬ I 158
def g4870 (I : Test) : Prop := ¬ g4869 I ∨ ¬ g4866 I
def g4871 (I : Test) : Prop := I 158 ∨ g4867 I
def g4872 (I : Test) : Prop := ¬ g4870 I ∨ ¬ I 286
def g4873 (I : Test) : Prop := ¬ g4872 I ∨ ¬ g4868 I
def g4874 (I : Test) : Prop := ¬ g4871 I ∨ ¬ I 286
def g4875 (I : Test) : Prop := ¬ g4874 I ∨ g4870 I
def g4876 (I : Test) : Prop := I 286 ∨ g4871 I
def g4877 (I : Test) : Prop := ¬ g4875 I ∨ ¬ I 542
def g4878 (I : Test) : Prop := ¬ g4877 I ∨ g4873 I
def g4879 (I : Test) : Prop := ¬ g4876 I ∨ ¬ I 542
def g4880 (I : Test) : Prop := ¬ g4879 I ∨ g4875 I
def g4881 (I : Test) : Prop := I 542 ∨ g4876 I
def g4882 (I : Test) : Prop := ¬ I 30720 ∨ ¬ I 29696
def g4883 (I : Test) : Prop := I 29696 ∨ I 30720
def g4884 (I : Test) : Prop := ¬ g4883 I ∨ ¬ I 27648
def g4885 (I : Test) : Prop := ¬ g4884 I ∨ ¬ g4882 I
def g4886 (I : Test) : Prop := I 27648 ∨ g4883 I
def g4887 (I : Test) : Prop := ¬ g4886 I ∨ ¬ I 23552
def g4888 (I : Test) : Prop := ¬ g4887 I ∨ g4885 I
def g4889 (I : Test) : Prop := I 23552 ∨ g4886 I
def g4890 (I : Test) : Prop := ¬ g4889 I ∨ ¬ I 15360
def g4891 (I : Test) : Prop := ¬ g4890 I ∨ g4888 I
def g4892 (I : Test) : Prop := I 15360 ∨ g4889 I
def g4893 (I : Test) : Prop := I 27 ∨ I 23
def g4894 (I : Test) : Prop := I 15 ∨ g4893 I
def g4895 (I : Test) : Prop := ¬ I 27648 ∨ g4882 I
def g4896 (I : Test) : Prop := ¬ g4885 I ∨ ¬ I 23552
def g4897 (I : Test) : Prop := ¬ g4896 I ∨ ¬ g4895 I
def g4898 (I : Test) : Prop := ¬ g4888 I ∨ ¬ I 15360
def g4899 (I : Test) : Prop := ¬ g4898 I ∨ g4897 I
def g4900 (I : Test) : Prop := ¬ I 23 ∨ ¬ I 27
def g4901 (I : Test) : Prop := ¬ g4893 I ∨ ¬ I 15
def g4902 (I : Test) : Prop := ¬ g4901 I ∨ ¬ g4900 I
def g4903 (I : Test) : Prop := ¬ I 23552 ∨ g4895 I
def g4904 (I : Test) : Prop := ¬ g4897 I ∨ ¬ I 15360
def g4905 (I : Test) : Prop := ¬ g4904 I ∨ ¬ g4903 I
def g4906 (I : Test) : Prop := ¬ I 15 ∨ g4900 I
def g4907 (I : Test) : Prop := ¬ I 15360 ∨ g4903 I
def g4908 (I : Test) : Prop := ¬ I 90 ∨ ¬ I 58
def g4909 (I : Test) : Prop := I 58 ∨ I 90
def g4910 (I : Test) : Prop := ¬ I 154 ∨ g4908 I
def g4911 (I : Test) : Prop := ¬ g4909 I ∨ ¬ I 154
def g4912 (I : Test) : Prop := ¬ g4911 I ∨ ¬ g4908 I
def g4913 (I : Test) : Prop := I 154 ∨ g4909 I
def g4914 (I : Test) : Prop := ¬ g4912 I ∨ ¬ I 282
def g4915 (I : Test) : Prop := ¬ g4914 I ∨ ¬ g4910 I
def g4916 (I : Test) : Prop := ¬ g4913 I ∨ ¬ I 282
def g4917 (I : Test) : Prop := ¬ g4916 I ∨ g4912 I
def g4918 (I : Test) : Prop := I 282 ∨ g4913 I
def g4919 (I : Test) : Prop := ¬ g4917 I ∨ ¬ I 538
def g4920 (I : Test) : Prop := ¬ g4919 I ∨ g4915 I
def g4921 (I : Test) : Prop := ¬ g4918 I ∨ ¬ I 538
def g4922 (I : Test) : Prop := ¬ g4921 I ∨ g4917 I
def g4923 (I : Test) : Prop := I 538 ∨ g4918 I
def g4924 (I : Test) : Prop := ¬ I 2074 ∨ ¬ I 1050
def g4925 (I : Test) : Prop := I 1050 ∨ I 2074
def g4926 (I : Test) : Prop := ¬ g4925 I ∨ ¬ I 4122
def g4927 (I : Test) : Prop := ¬ g4926 I ∨ ¬ g4924 I
def g4928 (I : Test) : Prop := I 4122 ∨ g4925 I
def g4929 (I : Test) : Prop := ¬ g4928 I ∨ ¬ I 8218
def g4930 (I : Test) : Prop := ¬ g4929 I ∨ g4927 I
def g4931 (I : Test) : Prop := I 8218 ∨ g4928 I
def g4932 (I : Test) : Prop := ¬ g4931 I ∨ ¬ I 16410
def g4933 (I : Test) : Prop := ¬ g4932 I ∨ g4930 I
def g4934 (I : Test) : Prop := I 16410 ∨ g4931 I
def g4935 (I : Test) : Prop := ¬ I 86 ∨ ¬ I 54
def g4936 (I : Test) : Prop := I 54 ∨ I 86
def g4937 (I : Test) : Prop := ¬ I 150 ∨ g4935 I
def g4938 (I : Test) : Prop := ¬ g4936 I ∨ ¬ I 150
def g4939 (I : Test) : Prop := ¬ g4938 I ∨ ¬ g4935 I
def g4940 (I : Test) : Prop := I 150 ∨ g4936 I
def g4941 (I : Test) : Prop := ¬ g4939 I ∨ ¬ I 278
def g4942 (I : Test) : Prop := ¬ g4941 I ∨ ¬ g4937 I
def g4943 (I : Test) : Prop := ¬ g4940 I ∨ ¬ I 278
def g4944 (I : Test) : Prop := ¬ g4943 I ∨ g4939 I
def g4945 (I : Test) : Prop := I 278 ∨ g4940 I
def g4946 (I : Test) : Prop := ¬ g4944 I ∨ ¬ I 534
def g4947 (I : Test) : Prop := ¬ g4946 I ∨ g4942 I
def g4948 (I : Test) : Prop := ¬ g4945 I ∨ ¬ I 534
def g4949 (I : Test) : Prop := ¬ g4948 I ∨ g4944 I
def g4950 (I : Test) : Prop := I 534 ∨ g4945 I
def g4951 (I : Test) : Prop := ¬ I 2070 ∨ ¬ I 1046
def g4952 (I : Test) : Prop := I 1046 ∨ I 2070
def g4953 (I : Test) : Prop := ¬ g4952 I ∨ ¬ I 4118
def g4954 (I : Test) : Prop := ¬ g4953 I ∨ ¬ g4951 I
def g4955 (I : Test) : Prop := I 4118 ∨ g4952 I
def g4956 (I : Test) : Prop := ¬ g4955 I ∨ ¬ I 8214
def g4957 (I : Test) : Prop := ¬ g4956 I ∨ g4954 I
def g4958 (I : Test) : Prop := I 8214 ∨ g4955 I
def g4959 (I : Test) : Prop := ¬ g4958 I ∨ ¬ I 16406
def g4960 (I : Test) : Prop := ¬ g4959 I ∨ g4957 I
def g4961 (I : Test) : Prop := I 16406 ∨ g4958 I
def g4962 (I : Test) : Prop := ¬ I 78 ∨ ¬ I 46
def g4963 (I : Test) : Prop := I 46 ∨ I 78
def g4964 (I : Test) : Prop := ¬ I 142 ∨ g4962 I
def g4965 (I : Test) : Prop := ¬ g4963 I ∨ ¬ I 142
def g4966 (I : Test) : Prop := ¬ g4965 I ∨ ¬ g4962 I
def g4967 (I : Test) : Prop := I 142 ∨ g4963 I
def g4968 (I : Test) : Prop := ¬ g4966 I ∨ ¬ I 270
def g4969 (I : Test) : Prop := ¬ g4968 I ∨ ¬ g4964 I
def g4970 (I : Test) : Prop := ¬ g4967 I ∨ ¬ I 270
def g4971 (I : Test) : Prop := ¬ g4970 I ∨ g4966 I
def g4972 (I : Test) : Prop := I 270 ∨ g4967 I
def g4973 (I : Test) : Prop := ¬ g4971 I ∨ ¬ I 526
def g4974 (I : Test) : Prop := ¬ g4973 I ∨ g4969 I
def g4975 (I : Test) : Prop := ¬ g4972 I ∨ ¬ I 526
def g4976 (I : Test) : Prop := ¬ g4975 I ∨ g4971 I
def g4977 (I : Test) : Prop := I 526 ∨ g4972 I
def g4978 (I : Test) : Prop := ¬ I 2062 ∨ ¬ I 1038
def g4979 (I : Test) : Prop := I 1038 ∨ I 2062
def g4980 (I : Test) : Prop := ¬ g4979 I ∨ ¬ I 4110
def g4981 (I : Test) : Prop := ¬ g4980 I ∨ ¬ g4978 I
def g4982 (I : Test) : Prop := I 4110 ∨ g4979 I
def g4983 (I : Test) : Prop := ¬ g4982 I ∨ ¬ I 8206
def g4984 (I : Test) : Prop := ¬ g4983 I ∨ g4981 I
def g4985 (I : Test) : Prop := I 8206 ∨ g4982 I
def g4986 (I : Test) : Prop := ¬ g4985 I ∨ ¬ I 16398
def g4987 (I : Test) : Prop := ¬ g4986 I ∨ g4984 I
def g4988 (I : Test) : Prop := I 16398 ∨ g4985 I
def g4989 (I : Test) : Prop := ¬ I 30720 ∨ I 29696
def g4990 (I : Test) : Prop := ¬ I 62 ∨ I 94
def g4991 (I : Test) : Prop := ¬ g4990 I ∨ ¬ g4989 I
def g4992 (I : Test) : Prop := ¬ I 1054 ∨ I 2078
def g4993 (I : Test) : Prop := ¬ g4992 I ∨ g4991 I
def g4994 (I : Test) : Prop := ¬ I 29696 ∨ I 27648
def g4995 (I : Test) : Prop := ¬ g4994 I ∨ ¬ I 27
def g4996 (I : Test) : Prop := ¬ I 94 ∨ I 158
def g4997 (I : Test) : Prop := ¬ g4996 I ∨ g4995 I
def g4998 (I : Test) : Prop := ¬ I 2078 ∨ I 4126
def g4999 (I : Test) : Prop := ¬ g4998 I ∨ g4997 I
def g5000 (I : Test) : Prop := ¬ I 27 ∨ I 23
def g5001 (I : Test) : Prop := ¬ I 27648 ∨ I 23552
def g5002 (I : Test) : Prop := ¬ g5001 I ∨ ¬ g5000 I
def g5003 (I : Test) : Prop := ¬ I 158 ∨ I 286
def g5004 (I : Test) : Prop := ¬ g5003 I ∨ g5002 I
def g5005 (I : Test) : Prop := ¬ I 4126 ∨ I 8222
def g5006 (I : Test) : Prop := ¬ g5005 I ∨ g5004 I
def g5007 (I : Test) : Prop := ¬ I 23 ∨ I 15
def g5008 (I : Test) : Prop := ¬ I 23552 ∨ I 15360
def g5009 (I : Test) : Prop := ¬ g5008 I ∨ ¬ g5007 I
def g5010 (I : Test) : Prop := ¬ I 286 ∨ I 542
def g5011 (I : Test) : Prop := ¬ g5010 I ∨ g5009 I
def g5012 (I : Test) : Prop := ¬ I 8222 ∨ I 16414
def g5013 (I : Test) : Prop := ¬ g5012 I ∨ g5011 I

def aux (I : Test) (i : Nat) : Prop := (if i < 4940 then (if i < 4903 then (if i < 4884 then (if i < 4875 then (if i < 4870 then (if i < 4868 then (if i < 4867 then g4866 I else g4867 I) else (if i < 4869 then g4868 I else g4869 I)) else (if i < 4872 then (if i < 4871 then g4870 I else g4871 I) else (if i < 4873 then g4872 I else (if i < 4874 then g4873 I else g4874 I)))) else (if i < 4879 then (if i < 4877 then (if i < 4876 then g4875 I else g4876 I) else (if i < 4878 then g4877 I else g4878 I)) else (if i < 4881 then (if i < 4880 then g4879 I else g4880 I) else (if i < 4882 then g4881 I else (if i < 4883 then g4882 I else g4883 I))))) else (if i < 4893 then (if i < 4888 then (if i < 4886 then (if i < 4885 then g4884 I else g4885 I) else (if i < 4887 then g4886 I else g4887 I)) else (if i < 4890 then (if i < 4889 then g4888 I else g4889 I) else (if i < 4891 then g4890 I else (if i < 4892 then g4891 I else g4892 I)))) else (if i < 4898 then (if i < 4895 then (if i < 4894 then g4893 I else g4894 I) else (if i < 4896 then g4895 I else (if i < 4897 then g4896 I else g4897 I))) else (if i < 4900 then (if i < 4899 then g4898 I else g4899 I) else (if i < 4901 then g4900 I else (if i < 4902 then g4901 I else g4902 I)))))) else (if i < 4921 then (if i < 4912 then (if i < 4907 then (if i < 4905 then (if i < 4904 then g4903 I else g4904 I) else (if i < 4906 then g4905 I else g4906 I)) else (if i < 4909 then (if i < 4908 then g4907 I else g4908 I) else (if i < 4910 then g4909 I else (if i < 4911 then g4910 I else g4911 I)))) else (if i < 4916 then (if i < 4914 then (if i < 4913 then g4912 I else g4913 I) else (if i < 4915 then g4914 I else g4915 I)) else (if i < 4918 then (if i < 4917 then g4916 I else g4917 I) else (if i < 4919 then g4918 I else (if i < 4920 then g4919 I else g4920 I))))) else (if i < 4930 then (if i < 4925 then (if i < 4923 then (if i < 4922 then g4921 I else g4922 I) else (if i < 4924 then g4923 I else g4924 I)) else (if i < 4927 then (if i < 4926 then g4925 I else g4926 I) else (if i < 4928 then g4927 I else (if i < 4929 then g4928 I else g4929 I)))) else (if i < 4935 then (if i < 4932 then (if i < 4931 then g4930 I else g4931 I) else (if i < 4933 then g4932 I else (if i < 4934 then g4933 I else g4934 I))) else (if i < 4937 then (if i < 4936 then g4935 I else g4936 I) else (if i < 4938 then g4937 I else (if i < 4939 then g4938 I else g4939 I))))))) else (if i < 4977 then (if i < 4958 then (if i < 4949 then (if i < 4944 then (if i < 4942 then (if i < 4941 then g4940 I else g4941 I) else (if i < 4943 then g4942 I else g4943 I)) else (if i < 4946 then (if i < 4945 then g4944 I else g4945 I) else (if i < 4947 then g4946 I else (if i < 4948 then g4947 I else g4948 I)))) else (if i < 4953 then (if i < 4951 then (if i < 4950 then g4949 I else g4950 I) else (if i < 4952 then g4951 I else g4952 I)) else (if i < 4955 then (if i < 4954 then g4953 I else g4954 I) else (if i < 4956 then g4955 I else (if i < 4957 then g4956 I else g4957 I))))) else (if i < 4967 then (if i < 4962 then (if i < 4960 then (if i < 4959 then g4958 I else g4959 I) else (if i < 4961 then g4960 I else g4961 I)) else (if i < 4964 then (if i < 4963 then g4962 I else g4963 I) else (if i < 4965 then g4964 I else (if i < 4966 then g4965 I else g4966 I)))) else (if i < 4972 then (if i < 4969 then (if i < 4968 then g4967 I else g4968 I) else (if i < 4970 then g4969 I else (if i < 4971 then g4970 I else g4971 I))) else (if i < 4974 then (if i < 4973 then g4972 I else g4973 I) else (if i < 4975 then g4974 I else (if i < 4976 then g4975 I else g4976 I)))))) else (if i < 4995 then (if i < 4986 then (if i < 4981 then (if i < 4979 then (if i < 4978 then g4977 I else g4978 I) else (if i < 4980 then g4979 I else g4980 I)) else (if i < 4983 then (if i < 4982 then g4981 I else g4982 I) else (if i < 4984 then g4983 I else (if i < 4985 then g4984 I else g4985 I)))) else (if i < 4990 then (if i < 4988 then (if i < 4987 then g4986 I else g4987 I) else (if i < 4989 then g4988 I else g4989 I)) else (if i < 4992 then (if i < 4991 then g4990 I else g4991 I) else (if i < 4993 then g4992 I else (if i < 4994 then g4993 I else g4994 I))))) else (if i < 5004 then (if i < 4999 then (if i < 4997 then (if i < 4996 then g4995 I else g4996 I) else (if i < 4998 then g4997 I else g4998 I)) else (if i < 5001 then (if i < 5000 then g4999 I else g5000 I) else (if i < 5002 then g5001 I else (if i < 5003 then g5002 I else g5003 I)))) else (if i < 5009 then (if i < 5006 then (if i < 5005 then g5004 I else g5005 I) else (if i < 5007 then g5006 I else (if i < 5008 then g5007 I else g5008 I))) else (if i < 5011 then (if i < 5010 then g5009 I else g5010 I) else (if i < 5012 then g5011 I else (if i < 5013 then g5012 I else g5013 I))))))))

def e0 (I : Test) : Prop := ¬ I 31 ∨ False
def e1 (I : Test) : Prop := ¬ I 31744 ∨ False
def e2 (I : Test) : Prop := I 1054 ∨ I 2078 ∨ I 4126 ∨ I 8222 ∨ I 16414 ∨ g4878 I ∨ False
def e3 (I : Test) : Prop := g4891 I ∨ False
def e4 (I : Test) : Prop := g4894 I ∨ ¬ g4899 I ∨ False
def e5 (I : Test) : Prop := g4902 I ∨ ¬ g4905 I ∨ False
def e6 (I : Test) : Prop := ¬ g4906 I ∨ g4907 I ∨ False
def e7 (I : Test) : Prop := I 27 ∨ g4920 I ∨ g4933 I ∨ False
def e8 (I : Test) : Prop := I 23 ∨ g4947 I ∨ g4960 I ∨ False
def e9 (I : Test) : Prop := I 15 ∨ g4974 I ∨ g4987 I ∨ False
def e10 (I : Test) : Prop := ¬ I 29696 ∨ I 30720 ∨ False
def e11 (I : Test) : Prop := ¬ g4989 I ∨ ¬ I 94 ∨ I 62 ∨ False
def e12 (I : Test) : Prop := g4991 I ∨ ¬ I 2078 ∨ I 1054 ∨ False
def e13 (I : Test) : Prop := ¬ I 27 ∨ ¬ I 27648 ∨ I 29696 ∨ False
def e14 (I : Test) : Prop := g4995 I ∨ ¬ I 158 ∨ I 94 ∨ False
def e15 (I : Test) : Prop := g4997 I ∨ ¬ I 4126 ∨ I 2078 ∨ False
def e16 (I : Test) : Prop := ¬ I 23 ∨ I 27 ∨ False
def e17 (I : Test) : Prop := ¬ g5000 I ∨ ¬ I 23552 ∨ I 27648 ∨ False
def e18 (I : Test) : Prop := g5002 I ∨ ¬ I 286 ∨ I 158 ∨ False
def e19 (I : Test) : Prop := g5004 I ∨ ¬ I 8222 ∨ I 4126 ∨ False
def e20 (I : Test) : Prop := ¬ I 15 ∨ I 23 ∨ False
def e21 (I : Test) : Prop := ¬ g5007 I ∨ ¬ I 15360 ∨ I 23552 ∨ False
def e22 (I : Test) : Prop := g5009 I ∨ ¬ I 542 ∨ I 286 ∨ False
def e23 (I : Test) : Prop := g5011 I ∨ ¬ I 16414 ∨ I 8222 ∨ False

def Special (I : Test) :=
  e0 I ∧
  e1 I ∧
  e2 I ∧
  e3 I ∧
  e4 I ∧
  e5 I ∧
  e6 I ∧
  e7 I ∧
  e8 I ∧
  e9 I ∧
  e10 I ∧
  e11 I ∧
  e12 I ∧
  e13 I ∧
  e14 I ∧
  e15 I ∧
  e16 I ∧
  e17 I ∧
  e18 I ∧
  e19 I ∧
  e20 I ∧
  e21 I ∧
  e22 I ∧
  e23 I

end Rota.Fifteen.Two
