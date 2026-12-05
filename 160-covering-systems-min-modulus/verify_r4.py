"""Rebuild the local R4 integer witness and replay its exact checks."""

from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
S = 2**54
DEFAULT_K = 13225
SCHEDULE_HASH = "2987c800c0aa7f28ec8363edfdb29dcde547810777d3eb49cdf04dae9ad50fc1"
EXPECTED = {13224: 18015112577249301, 13225: 18013764182923982, 13278: 17999740206995727}


def run(args):
    if not __debug__:
        raise RuntimeError("The exact verifier requires Python assertions.")
    if len(args) > 1:
        raise SystemExit("usage: python3 -B verify_r4.py [K|--tests-only]")
    tests_only = args == ["--tests-only"]
    k = DEFAULT_K if not args or tests_only else int(args[0])
    if not 12000 <= k <= 13500:
        raise SystemExit("K must be between 12000 and 13500.")
    from verify_r1 import make_bins
    from test_r1 import (native_fixture, test_fibres, test_credits,
                         test_smooth_moments, test_kernel_and_tail,
                         test_profiled_credit, test_joint_exclusion)
    from test_r2 import (check_bridge, check_divisors_and_kernels, check_other_lemmas,
                         check_prefix, check_new_distributions)
    from test_r3 import check_crt, check_fixtures
    from test_r4 import check_r4
    assert (ROOT/"bins.h").read_text() == make_bins()
    assert sha256((ROOT/"schedule_r4.txt").read_bytes()).hexdigest() == SCHEDULE_HASH
    with tempfile.TemporaryDirectory(prefix=".check_r4.",dir=ROOT) as folder:
        env = {name:value for name,value in os.environ.items()
               if not name.startswith(("R2_","R3_","R4_"))}
        env["TMPDIR"] = folder
        binary = Path(folder)/"certify_r4"
        subprocess.run(["clang++","-std=c++20","-O3","-fsanitize=undefined,unsigned-integer-overflow",
                        "-fno-sanitize-recover=all","certify_r4.cpp","-o",str(binary)],
                       cwd=ROOT,env=env,check=True)
        assert test_fibres() == 24
        for test in (test_credits,test_smooth_moments,test_kernel_and_tail,
                     test_profiled_credit,test_joint_exclusion,check_bridge,check_other_lemmas):
            test()
        for test in (native_fixture,check_new_distributions,check_prefix,
                     check_divisors_and_kernels,check_fixtures):
            test(binary)
        covers=check_crt()
        masks, jets, chains = check_r4(binary)
        print(f"CRT covers {covers}. Checked {masks} triple-mask states, {jets} divisor profiles and {chains} small-chain bounds.",flush=True)
        if tests_only:
            return 0
        result=subprocess.run([binary,str(k)],cwd=ROOT,env=env,text=True,capture_output=True)
        if result.stderr:
            print(result.stderr,file=sys.stderr,end="")
        if result.returncode not in (0,1) or not result.stdout.startswith("K "):
            raise RuntimeError(f"Native certificate failed, exit {result.returncode}.")
        fields=result.stdout.splitlines()[0].split()
        r=dict(zip(fields[::2],map(int,fields[1::2]),strict=True))
        assert r["K"]==k and r["denominator"]==S
        assert r["rough_only"] >= r["bell"] >= r["general_bell"] >= 0
        assert r["stopping"]==r["floor23"]*max(0,r["base"]+r["rough_only"]-r["joint"])//S
        assert r["total"]==r["base"]+r["scalar"]-r["excluded"]-r["joint"]-r["stopping"]+r["far"]+r["infinite"]
        if k in EXPECTED:
            assert r["total"]==EXPECTED[k]
        won=r["total"]<S
        assert (result.returncode==0)==won
        conclusion=f"CERTIFIED minimum modulus at most {k-1}" if won else "No certificate at this cutoff"
        assert result.stdout.splitlines()[1:]==[conclusion]
        print(result.stdout,end="")
        return result.returncode


if __name__=="__main__":
    sys.exit(run(sys.argv[1:]))
