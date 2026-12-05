#!/usr/bin/env python3
# /// script
# requires-python = ">=3.12"
# dependencies = ["python-flint==0.9.0", "numpy==2.5.5"]
# ///
"""Rebuild the Track 145 R2 inequalities. Run with uv run --script verify_r2.py.

The radial map and game obstruction require only python-flint. The global
lower proof also uses the exact finite sign witnesses shipped in the R1 archive,
NumPy integer arrays, and a C++17 compiler. All acceptance tests use rational
numbers, directed real balls, or checked integer graph arithmetic.
"""
import argparse
import concurrent.futures
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from time import perf_counter

ROOT = Path(__file__).resolve().parent
try:
    from flint import arb, arb_poly, arb_series, ctx
except ModuleNotFoundError:
    # PEP 723 is also the installation recipe for an offline, prebuilt venv.
    uv = shutil.which('uv')
    if __name__ != '__main__' or uv is None:
        raise SystemExit('Install python-flint and NumPy as specified above, or use uv run --script verify_r2.py.')
    with tempfile.TemporaryDirectory(prefix='.r2-deps-',dir=ROOT) as local:
        env = dict(os.environ,UV_CACHE_DIR=str(Path(local)/'cache'),TMPDIR=local,
                   UV_PYTHON_DOWNLOADS='never',PYTHONDONTWRITEBYTECODE='1')
        interpreter = shutil.which('python3.12') or sys.executable
        process = subprocess.run([uv,'run','--no-project','--python',interpreter,'--script',
                                  str(Path(__file__).resolve()),*sys.argv[1:]],env=env)
    raise SystemExit(process.returncode)

ARCHIVE = ROOT / 'refs' / 'R1_evidence.tar.xz'
WITNESS = ROOT / 'refs' / 'R2_witness.json'

# Self-contained copy of the proposed witness for a verifier copied on its own.
# Full lower verification additionally reads the original finite sign evidence.
_EMBEDDED_WITNESS = (
    'c-qaJ`;ybhlE&Y~e+#I}y7MYT2hjr_rX!%6ZJ3=sF~Pg<?<+~RY|Cx?z}cNM2iaDsQdyZ_-s;kSZ=RkXK0Q3%e}4a8o44;aelu)d1uK?'
    'fEvcsVCb|9p)L2@})@pFM9Jj?%YI3FW-y81^+stR5V{XOT8%qaGC5Pg3wpiOqw_;YUhL}n?X?tbnU37{5CtO-{DOmHZoQ@#+=&f06{(v'
    'M+aFMH7OzoJHyJ7RZ{r2_g@!NLu_V3O1<EQO6$*cEz6Rdyu%tx4iRjz6L5yqx6H$|>({E@~c@8>7g%}+$i)R^Xu{W_6pQ{#?M?P8uDow'
    '%_u)73j|CNwc*WqwcZJ5llzPhqB|@AI%GmO`4DP|q-rY~m^Gc+y+rM8_tcV%YJh&T%4T6H~FwEbAI4QZ_M_{B8(cz!NQ-_)2LWk=~ppQ'
    'a16G_9Im1JPUndEYHOBeOBGXRW3UL^sW=7FtJtqEDyc6%u=7YDrqMlbuRM=C$`E?T)NhYRGhe~VJALyt`n^|F;>e?ntFAeXvK-K=6BLn'
    '?=}&O6K8E6roK;<;>1?li@t->O{CJqn0H~Pi`aip#8Q|aC_C+p6y|~MQ154TjYF6SrWyD%@@*8HpRu22@cX?+I}0=Z^UUMU07mKg*#z>'
    ';<7@+C_laDd8Juk(%!WCU%QJ_wA@~t-el~?Xa~SqW=@e#bC^Lt%IkZs*vpJNR!JR!!LYyt4%slQ)Vg#R`ZKCYlN7~`7Q<%-7%skF^k-8'
    '6@$kmy_*(~BD!r3(H%;9VsHbT(P#!+VuXX}WQ6leRWGlx3^nO)pOvCbTpJ*+#0*+|;V<jzVaEY4=qW+rDliIW&-LuoUUv!!G?`|p3??*'
    'DlD{83&$lsI^hG(f};mVFyS$aRR|afmhNA!VP29C93r_gpI9s_wNwE0)89-qqZolg$Q*l{A1Z<4&j*(lH0Vr_i`hPoBxmyTO-SxYiiB6'
    '3;x>mcn4JK+}AzHW(qR4i=oxTuY4uAuOfA2!TcXI>(iGK3K_6woZ)@=yh$)hTuxcL-34a2o|CS2wz+qPli}54k0Dudk&ua3{zJ~451d@'
    '0^cDG(GjX8mn7*l<QA>8FvO4%ON@~*#$?DOX4ep27Jc%D+y&{l-y&~M&X7YwmXRwN$B?WhKcr9`t)v5PNGbBhl!LP&Aq=k7@%B{3Rce('
    '{LlOBPPToj@!Ps*M(GNLV;CsRy3^_ZV&q%utxl~<Ia~m>wjvtCkJX5ezzFP=oC;>u4iRfx5$z|i(z(vWmaxJAf08n^)Y1!4Gx`bY;=ao'
    'a{wQZ<DZ?Dk@P?B8Wev%w2%<{byPb;_R+hS=$bI5*Z-YgHz92g*bK}s!D$M;BHH8c{oFf_Dd1KdE9)CWFWEnox4L=fd%un~@M$4AY8%~'
    '>}63WBc^s@C*TO}|nSDj8(duiT=ZEZI7o$pQ7ziauJ$ukVWEqp5>%P-QyeoDWQb58$N_k}#)_64i!gO&<+Zcx8i_1UgN6vPiH1E_sn|-'
    '8hul@yi^T;=>C~e2}y9VNncPU{KxE!~`R#GQ7m7^--H{X6cw15R#s(uG6eFs;y<&UvNSF0!&4Hv_yC8D)EL8Qr1TdRo0x$LnUOV?l=ey'
    'GZc^_8<#o>1`)h?%mg@f2|z5GtNo+N(nSkF##l7=m~t#~4oOl%R{d8ENl!Kd7CvG2&`jvX>7x~1gt=6nOv=`AXCJqZo3~>|J8bZ3@4q~'
    '7V}tQ9)P_I6x{h<+F(rQ7{xv-e*WlTe(A-fD?>0Y3kMBP|+<#Vb{PE$-=B*8jB>A-{x!2aOv0rn)c2C?}eQ))>)%RB4TdlWRZ?)cPz14'
    'ba=&hl*hTa-_Yv`@9x5nNYdu!~ivA3q)ntE&Mt*N)B-kN)B?yb4E=H8lnYw4|}x0c>odTZ&ewYS#ZT6=5lt+ltd*S(zh_W9{+7tbrq=M'
    '{$W3LwA2*SwMe;G=PrcrM(^ARGxOf@;Xa7#vVCpfeDTb>Z-PV4|Cxc^G8pA$CVC*NiiU9xfot_2QrsNKMd6*b8nGM~MrBPL^}bPL2=<s'
    'BnfGlLI6e2#`3lC7g!Mr~B{Q_s@Sk0TB0^Si%6mK7IZd<7zGwDXWLts}^LwG7rl=D80g3i1Lw9H?N37kq4WMzbQ^tCohWkWJq{qg|C36'
    '5t$e>eoB(U{U9rbt52Vzh{|cbB18=x{a!Iv@feflXO_)XMPjN-M)7rF6_aUvzW?;+_W61H{^|MS_8An*jc@LsKg>52j5ohM{rUJ&7V(;'
    'J;i{+BjI~x5WCx$0{?dbgZ}#;xZzf3~@tBQ9HycsEVsm-ADO}<)Qe2o}&wLF3PTFY)6?1BMjb)WBlc)q_GN-txb%Vob+oDpRieu{BdUT'
    'gG1o_z!Q9LrS#+KE$(EH)(zctEte{Y_j{@T1nD9;a{{`ihil#Ad-!}6sf^t}Cg|DY}#9M*B+y>bhGh~sakQvxT?%9uXff8I(X&f!28g}'
    'vbTu>BxILli%TiC@3xmsCS(PilwbzLnjQi6ZrOZV#p*mfYqYv$hZ}2^pbL`MTfZ=0#pfHSpJVI(=eFnv$K&k6hqb0brG5>Vh51Vb5|ku'
    'i2s+4rKFhNSOS#5Q6-zB6h*AGaTEF-?-p6k}i<&l=74OUUTb8PW_J2yl0e*R2ey5`DYESl3<2#D-Nj1)|uUN+m_stijYf(1E+H{ueiAA'
    '>g^af$Lt;geqm;$v}E?A`~D^jkYnb0B1ckHhi53ijAy^MGZNw*(^QKTSWTL|4Y*21kC`qZ_qg%Pc;2&I7A)hM0%<_GiRDK1=h}&TpyZ`'
    ';`ei8IGrT}CNerq4%8Ph>kzZA-ZY?xWLo5UPuVUC1(KxEEjl~_f`AZC|gwV{|F~gK3SjF-5{V!m6VS4adNq0j2Nv}r5`s>iUh{cP@MoJ'
    's0%(5cIPA301f#M38#-&UnWngTn{hUnyGmI`=SZX9BRI_2175{VCTtr@rRQRc87Z$egk70D_Uo$x#K_UJ><T6)qS{D$liOMg#pG{`|Ba'
    'DWHLv45`qv*5tPZVib)(TYCo{ITkvgRMd=)yhuOH7fBhmuc1drU?>6zgq%zO`D;uor&xW!~Q(9=Bh%kKezkif_8i$?We>&tLAv^5gc~_'
    'wC1xravAY`*YqqxPQ0#xZQr;4AeqN^MOW{o-}jn?sPBKXgRr>vSv}j6+JWs?lS#Sz5B77c{ptNp@pj*o62Kf;?w2+*597~M=x!7GF5b0'
    'bL`&wOSxyoacx%bwDxwnLvX3eAG)$1*UKG3Ev@?E+rhAwuhy{Aepu<MVa+X24rDPzKC_gEkcM||aO1_@-QA53;KO~uN9N;Us!>^cCF5x'
    '@?8Xi?M`|?9d*Ah?#ijnvbjc|@tG<QSyTmKHv=j-1)a`jG8#QDt;!vM@$)@aOQ*M-vkrYz?Th)}_fo$ISNkDhgV<?1N%xk{Py8{u?Y7y'
    'RJ$Lq+vX$_>P+;M%p-d)k7WaMi86l_J)Z&{l-a%~fK)B)HBpw?_f3+r8w8Y!h^UsklR-laL8P)_rQT3E_NTG;ys|FVNHACI&Uh|P{d(^'
    '3sx3;s|CD;m*88Ozp6jQ&(3w5Fi-n5y-JQNFt8HR+nhu^(#WOb<<gXu@(0<^g0TlHSzUiEQekc_DK?wz?4T%P+CgTFk!Mfqa)E<i5F`d'
    '{x%GDBo}--`H1vqSkim3n-7IbJD8z{@iJe+FeD*&(37;RAy>EIER0$3k|(M%}@UyY3+1>dT*i+W$3$<(n6m<L*MNwXZg6+M49yAK<^Ap'
    'hKq8v1U2fNE{#&Wkq>tlnhwCFR`1bp)e2aid!XRjXSEOXzSM&Bz7J?-7xZpN5=iEV@!&LK&*$|{r4d_*4p%$cQocmzHce@{gNRsbDCN{'
    'vX>Ewcg{;j5qd3J;<bBj?{?t~_^+;AI%ty4DKk5Mut+O<n6~H}*{YC~p`a(O<@@f~kNG+aIlr4bq@=Hj}lK5?>xH!{;)Tab_mjhfZwIp'
    '1GJubqFxQJGd^{KeQyNTd0`2&(O(;i2w$%*+BzkNdIMqEHY5<NgwTlEk>PoEH64g0UF9^x0!*Sc|@BFYiwG|!-r)))CF<&yK_2%J{>)-'
    'bo)Md>YRVsc>xbL%frIw`+cS1@;mEgmbrMt6w01p<V*xW`<)(HCj&O-nf>{=I-X9wQOpS<HXc7oE_#O=omZ1ly4Czo)(^Yrlq1+7Ogx&'
    'mxXO?a5I(^+o4;;ES+%%cr=Y)jToLX}i><fUMmncoh_oS8%b~#gSnWrF^P(ii<NZNqx5m%09)#nI0ii(IBrwTr9ODT<oh8OE>x=ZFkoC'
    'chM%17jU8dJlf{bT3F3Z*6EzdO+>8}rB}sPJ<kcX8&QV9zyO|MM1Xg{nm%Spgd~?=iFUkQc{z#uK8;roxB;j&ts!i+i{l%)X<73;>pg<'
    '%*+?l~RuFcEEpjPR=<E*>w$P9emiGwDHzKUKY?S1cO!1{?$7A?AQ!*Y_qumLe+jK_vOfs*vwDo-W7toKgZ*rhj%>4rTrj3h0;uLd5i-g'
    '@V7e6akJ+$Ev1&0;Pt#=_uq(~w+^Br^LiY_r%MXBav?{bCy`@m+8aQJH;Yob`}`{z!fPb+Ddkyqqh2qieQ&|+i68Y^M`3hBEQ=`ZGGx<'
    ')m3Qx7MH4xlRI*iV31xv?}XDMTtzuRV}Q#&IB!q^SxYh=j{ja280SMx|J0fVNW$JtDdc)|1DhK)c=}pxKfLrFI%<&-G|dbLC@?BS^0Is'
    'Ay07J=PMi^)4hK08*}M4U#F4P*6w&+k-({D~nMh)-#YimHGh^j$|Jy1)&ZhxfL+3zMr5??Ms@u%m6RF|2S0kf8+aoYeu+9hcH}#LNKg*'
    '7}gtSfHVb)O@)|Uxfs2RcE*wZ@cc>+hf$EWU>qb<I~{68r55dZTbcVg*CVGs8@J}|)_Y*6a1|`BL2I=Ok<Z~Vf~~okhT5a+9e0}LC7>&'
    '|aX0Hxggw(E)DS#n#NqtXQi?yux$4C#&rP{~qo`r*5pNY=h_F1COAAR;x2w7R37y*_RMWH@d3vjL#pN_-W_*x2@6r!(MCM(1-wH0y^~l'
    '<WnEguTb*4v($zzYx%=aNK*1Av+Ywch2;bql-tO)$P|BzUC(1q5^;3Jf+vrJ6`*Et@{W?g#!8ULa8qjH@SIP@P&JP3jNnXYi_Oc&OQdm'
    '{aLc^+T0Sd|wN0nQ-sn9hv|)OiUVe<*cjrmJa!pZJ2<>Q2;Ev&iH%dCfDO=@FD?WEav30?)j|$<@axOvWpE_}a1p_~9hfQh-v~enLR&n'
    'BVW8KW$MNewL6Ns!p~PRQdVg%fokRRa=H19`B$3^?qDj+`Rq%{O5L0pMEYV`Zj>^gBLskg7@<-V`5y3HECL+g>t+{AAtP+@Z0ki(jT@D'
    'U&lpDNpqvq7P;osDgg!~XjZinLT1vUY00kY1Q|h|IIE>49n>M<>TrtFv4h%=QIN>G@z5Ckh=@t^^GO??`(|V9EHJ)BhoM<jo?%5ZTZo('
    'feOIzhia^=dO4zIyI!IG}<FqEZ5hJx#(Mb~uM;L(ph?~QCQ$YFfCIy|6(gxGMI;N8)Iy+^x&#)1r>DhPoTMODV?NGQ@puBXd9ZpFrgvr'
    's5<dW1jhO9a5WaCjg2>?Ja_M8gBXAsnd&No7&R)_-R$lgdPOq|O;Hz8}hRYz_D;|ozN0t&}_ox!QR%nh6a;>JIe39-^wkK2ok^dowtlv'
    'G@Jxh70rVqE$0Mv|cr@%X`NPN48kK3ocKl(_oUu4f!;(NbVvE^{4P%GfT!1!KS(tN6zZQ)-u3j~(k2*q%g@N3{W*@{0nxW*HXWRMI=ZZ'
    'aLMcxfI&Pf1zT>1@&_{Ni$2D(i+dHnvN{>6Xei|c#*8*flh`9`YPj$$|8zsHI~lWGD(FdyTWu*>+ib+^xUOhHQ$J4b#y*p;^IAP4cuu*'
    '0AqIAseh%^vvwzvDXB<PGESDNqw_Cw?sbrnz=p=iwyRF%UShp<scTv{$nj$%L793oE%3<e;zFuey<Y0b8d?CY$OFNJW`8f5XsXhalaIu'
    'S*7WjN@5ZeX?>1C7z}%vydUXsAGm(vxMtb30v-9<Otdrkr|3hp>*_!cJI+JyY^`wa*mz!lB3e-Wd%bqcH*9fy(1uBWOH)#WH(>?>lN`9'
    '<^kS-}sK(yD&q+l>Wx*>2Pd8Z8t#G9DPc!b(?EDgU7wTj|!7}oqHJH?-2hy)L#Mha*uT;{%X?%n7Xk));)B7q3L;D{7fJC<~|O|rW-F!'
    'g0govjVYv_%8-c%58-5%DOyXJ?ww@UicVyvThUxrZjwZ(2grN-08x7K6}ykIq#pmAZj@lS*Qw6e5F4+DKE}B~OEzz-men7&;v(yv)7zl'
    't3qMo%Uux641%RYAqkGw2_GMC@H-f^_o*xlCQi%(+B7?x{JVx)Db#th`S7U5384f(`yHb9y@B<NsxoWa?!30%qa)Sh-^-i7}txwk_Bmb'
    'nna+#(?hjhOlM?eUK@+Fgk8t;D3{m|Bm0>YPTP9CHUy~v^?hxE&Tyw1E?T;UeXXhWofkM3a#pXcP8YMWo&k~zBCbkl)-LBXJ-`AI*oCA'
    ';r!7rh`!%%|gSkd-5ZZ~<Ic9BXqLRb2!hO~nFcC2jl$}o9)roUO8j(;QhJ(~<<VC^bY`pd-6iwhT-pldT(#SfV55Q#|<<@dml?rix@_?'
    'iVavN8(o=}@kz|)%Xn3`(}7g@(fv|Cs!09tX>SYL<?cjLUj5L2|Hu84P@MN3rCKt0Rl;JmdRtnci-5;2qzDsJSi<yQJ0p75shy*Nq7C;'
    'ApCO&9s5&?2EzHe(eydnyQ>$-KhTj9#9!7gNE+cqFLWC15qV+o~0uz6T^+9i#9wP9a$<aAXsNX5e-i>o`{4%6|eJKJQ{0+!s+KchrS_2'
    'sQvgX%yfA8(J<-I^>hm4RU8xN=rR40-M)Hd>6C7%)OAOR1lsiwk}s6eQ|K3y~$3E7?w6tCjDgzJgz47a1$1TqR9>1xBh1&K)(JA69FV&'
    '<K=l{?z4|U6DmshE&?Y^US5ArLeZ3PnzYqSRW6_rW|TE*zu*n&fezf8f`ihfrjx8%GPx*x6ioW*6yi;P;|1@b4GEMbcz>OiBU(oYbaM@'
    'H<Xi>{!lPE&Re$J@Xqo0F;k^W%5H2^Q2Kplbxi9`u`epr@4yDSMDnI>c3FY5Ov!5_=0rNk8{P<sLAD5m'
)


def load_witness():
    if WITNESS.is_file():
        return read_json(WITNESS)
    import base64, zlib
    return json.loads(zlib.decompress(base64.b85decode(_EMBEDDED_WITNESS)), parse_float=str)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def A(value):
    return arb(str(value))


def endpoint(ball, upper=True):
    value = ball.upper() if upper else ball.lower()
    require(value.is_finite(), 'nonfinite endpoint')
    n, e = value.man_exp()
    return F(int(n)) * F(2) ** int(e)


def rounded(ball, digits, upper=True):
    val = endpoint(ball, upper) * 10**digits
    return F(-(-val // 1) if upper else val // 1, 10**digits)


def read_json(path):
    return json.loads(path.read_text(), parse_float=str)


def laguerre_bins(edges, degree):
    """Integrals of the exponentially weighted Laguerre polynomials on bins."""
    columns = []
    for edge in edges:
        a, b = edge.numerator, edge.denominator
        weight = (-A(edge)).exp()
        previous, current, denominator = 0, 1, 1
        column = [weight]
        for k in range(1, degree + 1):
            following = ((2*k - 1)*b - a)*current - ((k - 1)*b)**2*previous
            denominator *= k*b
            difference = arb(following - k*b*current) / arb(denominator)
            column.append(weight*difference)
            previous, current = current, following
        columns.append(column)
    bins = [[a-b for a, b in zip(left, right)] for left, right in zip(columns, columns[1:])]
    return bins + [columns[-1]]


def radial_upper(w):
    ctx.prec = 160
    degree, order = w['laguerre_order'], w['arc_order']
    ctx.cap = order + 1
    edges = list(map(F, w['edges']))
    rho = F(w['gate_rho'])
    poly = [F(p, w['pden']) for p in w['poly']]
    slopes = [F(p, w['den']) for p in w['slopes']]
    require(edges and edges[0] == 0 and len(edges) == len(slopes), 'invalid gate partition')
    require(all(a < b for a, b in zip(edges, edges[1:])), 'unordered gate partition')
    require(0 < rho < 1 and sum(map(abs, poly)) <= 1, 'preprocessing budget')
    cosines = [(1-t*t)/(1+t*t) for t in slopes]
    sines = [2*t/(1+t*t) for t in slopes]
    radius = A(F(26, 25))
    mesh = arb.pi()/1024
    powers = [radius**(2*i+1) for i in range(len(poly))]
    norm = sum(abs(A(p))*r for p, r in zip(poly, powers))
    derivative = sum((2*i+1)*abs(A(p))*r for i, (p, r) in enumerate(zip(poly, powers)))
    samples = []
    for j in range(513):
        theta = j*mesh
        re_p = sum(A(p)*r*((2*i+1)*theta).cos() for i, (p, r) in enumerate(zip(poly, powers)))
        samples.append((radius*theta.cos(), re_p))
    coeff = [arb(0)]*(2*len(poly))
    coeff[1::2] = list(map(A, poly))
    gates = laguerre_bins(edges, degree)
    rho2 = A(rho*rho)
    damp = [rho2**k for k in range(degree+1)]
    # The kth coefficient of each half-line is the sum over its disjoint bins.
    remaining = [arb(0)]*len(edges)
    running = [arb(0)]*(degree+1)
    for i in range(len(edges)-1, 0, -1):
        running = [a+b for a, b in zip(running, gates[i])]
        remaining[i] = (running[0] - sum(a*a for a in running)).sqrt()
        require(remaining[i].is_finite(), 'uncertified Laguerre remainder')
    gate_error = arc_error = largest_real = arb(0)
    head = arb_poly([])
    previous = []
    for i in range(len(edges)):
        current = []
        for j in range(i+1):
            multiplicity = 1 if i == j else 2
            c, b = A(cosines[i]*cosines[j]), -A(sines[i]*sines[j])
            interpolation = mesh*(abs(c)*derivative + abs(b)*radius)/2
            bound = max(abs(c*p+b*z).upper() for z, p in samples) + interpolation
            require(bound < 1, 'arcsine leaves its analytic strip')
            largest_real = max(largest_real, bound.upper())
            modulus = (abs(c)*norm+abs(b)*radius)/(1-bound*bound).sqrt()
            arc_tail = modulus / (radius**order * (radius-1))
            arc_error += multiplicity*(gates[i][0]*gates[j][0]).sqrt()*arc_tail
            argument = [c*v for v in coeff]
            argument[1] += b
            # Only odd powers occur. Store z * h(z^2) as h.
            arc = arb_poly(arb_series(argument, order+1).asin().coeffs()[1::2])
            signed_gate = arb_poly([u*v*r for u, v, r in zip(gates[i], gates[j], damp)])
            head += multiplicity * (signed_gate*arc)
            current.append((arc, arc_tail))
            if j > 0:
                upper_neighbor = previous[j] if j < i else current[j-1]
                cells = [current[j], current[j-1], upper_neighbor, previous[j-1]]
                delta = cells[0][0] - cells[1][0] - cells[2][0] + cells[3][0]
                delta_norm = sum(abs(v) for v in delta.coeffs()) + sum(cell[1] for cell in cells)
                gate_error += multiplicity * remaining[i]*remaining[j]*delta_norm
        previous = current
    gate_error *= rho2**(degree+1)
    coeffs = head.coeffs()
    score = coeffs[0] - sum(abs(v) for v in coeffs[1:]) - arc_error - gate_error
    require(score > 0, 'nonpositive radial score')
    result = arb.pi()/(2*score)
    require(result < A(w['bound']), 'radial upper target')
    return dict(score=str(rounded(score, 15, False)), upper=str(rounded(result, 15)),
                gate_tail=str(rounded(gate_error, 16)), arc_tail=str(rounded(arc_error, 16)),
                max_real=str(rounded(largest_real, 12)))


def hermites(x, degree):
    h = [arb(1)]
    if degree > 0:
        h.append(x)
    for j in range(1, degree):
        h.append((x*h[-1] - arb(j).sqrt()*h[-2])/arb(j+1).sqrt())
    return h


def game_obstruction(w, game):
    """Give an actual response to a degree-21 game, lifted via independent triples."""
    ctx.prec = 192
    edges = list(map(F, w['edges']))
    levels = [F(t, w['den']) for t in w['thresholds']]
    require(edges and edges[0] == 0 and len(levels) == len(edges), 'response bins')
    require(all(a < b for a, b in zip(edges, edges[1:])), 'response partition')
    root2 = arb(2).sqrt()
    d0 = 1/(2*arb.pi()).sqrt()
    tails = []
    for x in map(A, edges):
        density = d0*(-x*x/2).exp()
        hs = hermites(x, 6)
        tails.append([(x/root2).erfc()/2] + [density*hs[k-1]/arb(k).sqrt() for k in range(1,8)])
    tails.append([arb(0)]*8)
    moments = [[arb(0)]*8 for _ in range(22)]
    for i, level in enumerate(map(A, levels)):
        hs = hermites(-level, 20)
        density = 2*d0*(-level*level/2).exp()
        profile = [(level/root2).erf()] + [density*hs[j-1]/arb(j).sqrt() for j in range(1,22)]
        for j in range(22):
            for k in range((1-j)%2, (21-j)//3 + 1, 2):
                moments[j][k] += 2*profile[j]*(tails[i][k]-tails[i+1][k])
    weights = [arb(0)]*11
    for j,row in enumerate(moments):
        for k,v in enumerate(row):
            m = j+3*k
            if m%2 and m<=21:
                weights[(m-1)//2] += (-1)**k*v*v
    score = sum(A(q)*v for q,v in zip(game,weights))
    require(score > 0, 'game response has wrong sign')
    return score, weights



def positive(matrix):
    """Interval LDL^T with strictly positive pivots proves positive definiteness."""
    n = len(matrix)
    lower = [[arb(0)]*n for _ in range(n)]
    pivots = []
    for i in range(n):
        for j in range(i):
            value = matrix[i][j] - sum(lower[i][k]*lower[j][k]*pivots[k] for k in range(j))
            lower[i][j] = value/pivots[j]
        pivot = matrix[i][i] - sum(lower[i][k]**2*pivots[k] for k in range(i))
        require(pivot > 0, 'matrix pivot does not prove positivity')
        pivots.append(pivot)
        lower[i][i] = arb(1)
    return lower, pivots


def inverse_form(factors, vector, other=None):
    lower, pivots = factors
    def forward(rhs):
        vals = []
        for i, v in enumerate(rhs):
            vals.append(v - sum(lower[i][k]*vals[k] for k in range(i)))
        return vals
    u = forward(vector)
    v = u if other is None else forward(other)
    return sum(a*b/d for a,b,d in zip(u,v,pivots))


def rotations(source_row):
    cost = F(0)
    gamma = [arb(0)]*22
    for cap in source_row['caps']:
        n = cap['N']
        weights = list(map(F, cap['weights']))
        require(n in (7,9) and len(weights)==(n-1)//2, 'invalid cycle')
        require(weights[0] >= sum(max(0,-v) for v in weights[1:]), 'infinite angular tail')
        values = []
        for signs in product((-1,1), repeat=n-1):
            word = (1,) + signs
            extended = word + tuple(-v for v in word)
            values.append(sum(w*sum(word[u]*extended[u+j] for u in range(n))
                              for j,w in enumerate(weights,1))/n)
        cost += max(values)
        for j,w in enumerate(weights,1):
            cosine = (arb.pi()*j/n).cos()
            for k in range(1,22,2):
                gamma[k] += A(w)*cosine**k
    return A(cost), gamma


def scalar_polynomial(row, game, repair, fibre, scale):
    require(scale > 0, 'nonpositive fibre multiplier')
    scale = A(scale)
    m = [[[scale*A(F(v)) for v in line] for line in mat] for mat in row['matrices']]
    require(len(m)==4 and all(len(mat)==11 and all(len(line)==11 for line in mat) for mat in m),
            'invalid row matrix sizes')
    require(all(F(mat[i][j])==F(mat[j][i]) for mat in row['matrices']
                for i in range(11) for j in range(11)), 'nonsymmetric source matrix')
    for mat in m:
        positive(mat)
    budget, gamma = rotations(row)
    budget *= scale
    gamma = [scale*g for g in gamma]
    coeff = [arb(0)]*22
    coeff[1::2] = list(map(A,game))
    require(game[0]==1 and all(abs(v)<=1 for v in game) and all(v>0 for v in repair), 'invalid game or repair')
    residual = [[(1-2*side)*v-g for v,g in zip(coeff,gamma)] for side in range(2)]
    residual[0][1] = arb(0)
    eta = list(map(A,repair))
    def block(side, parity, transverse, indices):
        mat = [[m[2*side+parity][j][k] for k in indices] for j in indices]
        for i,j in enumerate(indices):
            deg = 2*j+parity+transverse
            mat[i][i] += eta[2*side+parity]
            if deg <= 21:
                mat[i][i] -= residual[side][deg]
        return mat
    for side in range(2):
        for r in range(1,22):
            skip = int(side==0 and r==1)
            positive(block(side,1-r%2,r,range(skip,11)))
    h, k = (block(side,1,0,range(11)) for side in range(2))
    h_minor = positive([line[1:] for line in h[1:]])
    a = [scale*A(F(v)) for v in row['lh']]
    b = [scale*A(F(v)) for v in row['lk']]
    g = h[0][1:]
    constant = scale*fibre + eta[1] + budget + inverse_form(h_minor,a[1:]) + inverse_form(positive(k),b)
    linear = 2*(a[0]-inverse_form(h_minor,g,a[1:]))-scale*A(F(row['t']))
    square = 1-gamma[1]-h[0][0]+inverse_form(h_minor,g)
    root = (2/arb.pi()).sqrt()
    even_cost = max(repair[0],repair[2],repair[3])
    mixed_cost = sum(repair)/4
    extra = max(F(0),even_cost-repair[1],2*(mixed_cost-repair[1]))
    return constant, linear*root, square*root**2, extra


def cover_bound(rows, game, certificates, fibres):
    ctx.prec = 256
    start = F(0)
    worst = F(0)
    active = None
    polys = {}
    for record in certificates:
        i = record['row']
        stop = F(record['right'])
        require(start < stop <= 1, 'incomplete or unordered cover')
        raw_repair = record['repair']
        repairs = list(map(F,raw_repair)) if isinstance(raw_repair,list) else [F(raw_repair)]*4
        if len(repairs)==2:
            repairs = [repairs[0],repairs[0],repairs[1],repairs[1]]
        require(len(repairs)==4,'a repair is required for each parity and channel')
        scale = F(record.get('scale',1))
        key = (i,tuple(repairs),scale)
        if key not in polys:
            polys[key] = scalar_polynomial(rows[i],game,repairs,fibres[i],scale)
        aa,bb,c,extra = polys[key]
        pieces = record.get('pieces',1)
        require(isinstance(pieces,int) and 1<=pieces<=2000,'invalid subpanel count')
        width = (stop-start)/pieces
        for k in range(pieces):
            left, right = A(start+k*width), A(start+(k+1)*width)
            a,b = aa,bb
            if extra:
                middle = (left+right)/2
                radius = (-2*middle.log()).sqrt()
                probability = (radius/arb(2).sqrt()).erf()
                derivative = -(2/arb.pi()).sqrt()/radius
                a = aa+A(extra)*(probability-middle*derivative)
                b = bb+A(extra)*derivative
            end_value = max(endpoint(a+x*(b+c*x)) for x in (left,right))
            # The chord identity also handles a negative quadratic coefficient.
            value = end_value + max(F(0),-endpoint(c,False))*width**2/4
            if value > worst:
                worst, active = value,i
        start = stop
    require(start == 1, 'cover ends before one')
    norm = F(-(-worst*10**14//1),10**14)
    return norm,active


def unpack_old(path):
    require(hashlib.sha256(ARCHIVE.read_bytes()).hexdigest()==
            '18db5dd06db94c455c7d9a0cd92193b401fc7f15d366ff8863e337bf2c57fcd7',
            'unexpected source archive')
    with tarfile.open(ARCHIVE,'r:xz') as tar:
        for entry in tar:
            name = Path(entry.name)
            if not entry.isfile() or name.parts[:2] != ('hjm','lower'):
                continue
            if len(name.parts)<3 or name.parts[2] not in ('tools','inputs','certificates','baseline'):
                continue
            require(not name.is_absolute() and '..' not in name.parts, 'unsafe archive path')
            dest = path/name
            dest.parent.mkdir(parents=True,exist_ok=True)
            with dest.open('wb') as out:
                shutil.copyfileobj(tar.extractfile(entry),out)
    src = path/'hjm/lower'
    # Adapt HJM's MPFR binding conventions to public python-flint. Exact
    # Fractions enter Arb as rational strings. No recorded numeric bound changes.
    analytic = src/'tools/analytic.py'
    s = analytic.read_text()
    changes = [('return arb(F(x))','return arb(str(F(x)))'),
               ('F(m)*F(2)**e','F(int(m))*F(2)**int(e)'),
               ('.contains_zero()', '.contains(0)'),
               ('arb_mat([[ell[c*22+j]]','arb_mat([[A(ell[c*22+j])]'),
               ('arb_mat([row[bl:bl+22] for row in M[:22]])',
                'arb_mat([[A(v) for v in row[bl:bl+22]] for row in M[:22]])')]
    for old,new in changes:
        require(old in s,'incompatible archived numerical interface')
        s = s.replace(old,new)
    analytic.write_text(s)
    return src


def extra_binary(graph, replay, matrix, linear, constant, original, target, limit, ids=None):
    """Certify an unconstrained cap graph. A limit returns the current upper bound."""
    import numpy as np
    original_nodes = {node['id']:node for node in original['nodes']} if original else {}
    count = 0
    def visit(B,a,c,ids,node,remaining):
        nonlocal count
        if not len(a):
            return c
        upper, labels, _ = graph.roof(B,a,c)
        count += 1
        if upper <= target or np.all(labels) or (node is None and (remaining<=0 or count>=limit)):
            return upper
        fixed = np.flatnonzero(labels)
        bb,aa,cc,rest = replay.eliminate(B,a,c,fixed,labels[fixed])
        indices = ids[rest]
        if not len(aa):
            return min(upper,cc)
        if node is not None and node['kind']=='split':
            index = int(np.flatnonzero(indices==node['variable'])[0])
            children = [original_nodes[k] for k in node['children']]
        else:
            index = int(np.argmax(np.abs(bb).sum(axis=1)))
            children = [None,None]
        bounds = []
        for sign,child in zip((-1,1),children):
            b2,a2,c2,rr = replay.eliminate(bb,aa,cc,[index],[sign])
            bounds.append(visit(b2,a2,c2,indices[rr],child,remaining-int(node is None)))
        return min(upper,max(bounds))
    if ids is None:
        ids = np.arange(len(linear))
    return visit(matrix,linear,constant,ids,original_nodes.get(0),16)


def finite_graph(src, i, record, B, a, c, mean):
    import graph, replay
    data = read_json(src/'certificates'/f'row{i}.json')
    proof = data['proof']
    require(data['row']==i and graph.symmetry(B,a,mean),'unverified sign-reflection symmetry')
    prefix = len(a)//4
    # The requested ceiling is a proposal. Each rectangle is independently
    # proved below it. A larger local ceiling makes irrelevant branches cheap.
    ceiling = record['bound'] if record else proof.get('max_upper_integer',proof.get('certified_upper_integer'))
    require(isinstance(ceiling,int),'missing integer ceiling')
    if data['method']=='binary':
        require((not record or record.get('binary_refine')) and proof['reflection_prefix']==[[prefix,1]],
                'incorrect symmetry prefix on binary refinement')
        bb,aa,cc,ids = replay.eliminate(B,a,c,[prefix],[1])
        bound = extra_binary(graph,replay,bb,aa,cc,proof,ceiling,record['limit'] if record else 0,ids)
        require(bound<=ceiling,'binary sign certificate failed')
        return ceiling
    require(data['method']=='boxes' and proof['prefix']==[prefix,1],'invalid rectangle proof')
    fields = [replay.field_coordinate(a),mean]
    norms = [sum(abs(int(x)) for x in v) for v in fields]
    gains = record['gains'] if record else {}
    table = replay.checked_node_map(proof['nodes'])
    visited, seen, upper_bounds = set(),set(),[]
    stack = [(0,[-65536,-65536],[65536,65536])]
    while stack:
        idx,lo,hi = stack.pop()
        require(idx not in visited,'repeated rectangle')
        visited.add(idx)
        node = table[idx]
        require(node['lo']==lo and node['hi']==hi,'rectangle gap or endpoint mismatch')
        kind = node['kind']
        if kind=='split':
            k,mid = node['coordinate'],node['at']
            require(k in (0,1) and isinstance(mid,int) and lo[k]<mid<hi[k],'invalid rectangle split')
            l2,h2 = lo.copy(),hi.copy()
            l2[k],h2[k] = mid,mid
            stack.extend([(2*idx+1,lo,h2),(2*idx+2,l2,hi)])
            continue
        if kind=='empty':
            al,be,_ = node['facet']
            require(type(al) is int and type(be) is int,'noninteger supporting normal')
            support = sum((al*int(x)+be*int(y) if j==prefix else abs(al*int(x)+be*int(y)))
                          for j,(x,y) in enumerate(zip(*fields)))
            minimum = sum(w*n*(lo[k] if w>=0 else hi[k])
                          for k,(w,n) in enumerate(zip((al,be),norms)))
            require(minimum>65536*support,'rectangle support does not prove exclusion')
            continue
        require(kind in ('flow','branch'),'missing rectangle proof')
        key = str(idx)
        cap = node['certificate']
        prices = cap['prices']
        if key in gains:
            proposal,expected = gains[key]
            if isinstance(proposal,list):
                method,target,limit,*extra = proposal
            else:
                method,target,limit,extra = proposal,record['target'],record['limit'],[]
            seen.add(key)
            def split_box(box,k):
                low,high = box
                mid = (low[k]+high[k])//2
                low2,high2 = low.copy(),high.copy()
                low2[k],high2[k] = mid,mid
                require(low[k]<mid<high[k],'degenerate extra split')
                return (low,high2),(low2,high)
            if method == 'box':
                axis = max(range(2),key=lambda j:prices[j]*(hi[j]-lo[j])**2)
                recipe = [axis,0,0]
            elif method == 'nested':
                require(len(extra)==1,'missing subdivision tree')
                recipe = extra[0]
            else:
                require(method=='deep','unknown finite refinement')
                recipe = 0
            def certify_box(box,tree):
                if tree != 0:
                    require(len(tree)==3 and tree[0] in (0,1),'invalid extra subdivision')
                    children = split_box(box,tree[0])
                    return max(certify_box(child,subtree) for child,subtree in zip(children,tree[1:]))
                bb,aa,cc,err = replay.regenerated_caps(B,a,c,fields,box,prices,len(a)//4)
                old_tree = cap.get('tree') if method=='deep' else None
                branch_limit = limit if method=='deep' else 35
                return extra_binary(graph,replay,bb,aa,cc,old_tree,ceiling-err,branch_limit)+err
            bound = certify_box((lo,hi),recipe)
            require(bound<=ceiling,'new finite leaf exceeds the row ceiling')
        else:
            bb,aa,cc,err = replay.regenerated_caps(B,a,c,fields,(lo,hi),prices,prefix)
            if kind=='flow':
                bound = graph.roof(bb,aa,cc)[0]+err
            else:
                tree = cap['tree']
                bound = extra_binary(graph,replay,bb,aa,cc,tree,ceiling-err,0)+err
        upper_bounds.append(bound)
    require(visited==set(table) and seen==set(gains),'incomplete rectangle tree or extra receipt')
    bound = max(upper_bounds)
    require(bound<=ceiling,'finite bound exceeds proposed ceiling')
    return ceiling


def fibre_worker(src, output, i, record, library):
    os.environ['KG_EXACT_GRAPH_LIBRARY'] = str(library)
    sys.path.insert(0,str(src/'tools'))
    import graph, replay
    ctx.prec = 384
    meta,path = replay.regenerate_analytic(src,i,output)
    B,a,c,graph_error,mean = graph.build(path)
    maximum = finite_graph(src,i,record,B,a,c,mean)
    interior,exterior = F(meta['interpolation_and_tail_error']),F(meta['tail_error'])
    require(0<=exterior<=interior,'fibre error ledger')
    base = F(maximum,2**44)+graph_error+F(meta['fixed_point_input_error'])
    ctx.prec=160
    revised = A(base+exterior)+(A(F(13,35))).sqrt()*A(interior-exterior)
    return i,rounded(revised,32),(base,interior,exterior)


def load_source_rows(src):
    frozen = src/'baseline/lower_push_20260906/multiple_caps/best_candidate/frozen_rows.json'
    return read_json(frozen)['rows']


def lower_full(w, workers):
    require(__debug__, 'run without Python -O; the archived verifier uses assertions')
    compiler = shutil.which(os.environ.get('CXX','c++'))
    require(compiler is not None, 'a C++17 compiler is required for the finite sign graphs')
    with tempfile.TemporaryDirectory(prefix='.r2-replay-',dir=ROOT) as temp:
        work = Path(temp)
        os.environ['TMPDIR'] = str(work)
        os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
        os.environ['OPENBLAS_NUM_THREADS'] = '1'
        os.environ['OMP_NUM_THREADS'] = '1'
        src = unpack_old(work)
        library = work/'exact_graph.so'
        subprocess.run([compiler,'-O3','-std=c++17','-fPIC','-shared',
                        str(src/'tools/exact_graph.cpp'),'-o',str(library)],check=True)
        records = w['refinements']
        cover = w['cover']
        indices = sorted({r['row'] for r in cover})
        require(set(map(int,records)).issubset(indices),'unused finite proof')
        results = {}
        with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as pool:
            futures = [pool.submit(fibre_worker,src,work/'verified',i,records.get(str(i)),library)
                       for i in indices]
            for f in concurrent.futures.as_completed(futures):
                i,value,parts = f.result()
                if 'fibre_receipts' in w:
                    stored = list(map(F,w['fibre_receipts'][str(i)]))
                    require(all(a<=b for a,b in zip(parts,stored)) and len(stored)==3,
                            'regenerated fibre exceeds a fast-path receipt')
                results[i] = A(value)
                print(f'Verified fibre {i} ({len(results)}/{len(indices)})',flush=True)
        game = list(map(F,w['q']))
        norm, row = cover_bound(load_source_rows(src),game,cover,results)
        require(norm<=F(w['norm_bound']), 'global lower target')
        return {'game_norm':str(norm),'lower':str(1/norm),'active_row':row,'fibres':len(indices)}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    modes=ap.add_mutually_exclusive_group()
    modes.add_argument('--upper-only',action='store_true',help='check the two response games and the independent radial upper proof without the R1 archive')
    modes.add_argument('--quick',action='store_true',help='regenerate upper and response proofs, check the lower matrices and cover relative to fibre receipts')
    ap.add_argument('--workers',type=int,default=8,help='parallel workers for the full lower proof')
    args=ap.parse_args()
    require(1<=args.workers<=32,'worker count must be between 1 and 32')
    half=F(1,2)
    ratio_sq=32*(9*half**5/5-24*half**6/6+16*half**7/7)
    require(ratio_sq==F(13,35),'incorrect squared Peano factor')
    w=load_witness()
    start=perf_counter()
    q_original = list(map(F,w['original_q']))
    published = (10**12,-654509751718,-159925966134,47785078787,86465878916,
                 76371662489,72282834573,-4420811526,-58106583958,-41412929910,16668224599)
    require(q_original==[F(v,10**12) for v in published], 'wrong original game')
    old,weights=game_obstruction(w['response'],q_original)
    new,_=game_obstruction(w['response'],list(map(F,w['lower']['q'])))
    require(old>A(w['response']['old_min']),'original game obstruction')
    require(new>A(w['response']['new_min']),'new game obstruction')
    out={'radial':radial_upper(w['radial']),
         'original_game_response_at_least':str(rounded(old,15,False)),
         'new_game_response_at_least':str(rounded(new,15,False)),
         'necessary_linf_change_from_original_for_1774':str(rounded(
             (old-A(F(500,887)))/sum(abs(v) for v in weights[1:]),12,False))}
    if args.quick:
        if 'fibre_receipts' in w['lower']:
            with tarfile.open(ARCHIVE,'r:xz') as tar:
                member = 'hjm/lower/baseline/lower_push_20260906/multiple_caps/best_candidate/frozen_rows.json'
                rows = json.load(tar.extractfile(member),parse_float=str)['rows']
            ceilings = {}
            for i,parts in w['lower']['fibre_receipts'].items():
                base,e,t = map(F,parts)
                require(0<=t<=e,'invalid fast-path fibre receipt')
                ceilings[int(i)] = A(rounded(A(base+t)+A(F(13,35)).sqrt()*A(e-t),32))
            norm,_ = cover_bound(rows,list(map(F,w['lower']['q'])),w['lower']['cover'],ceilings)
            require(norm<=F(w['lower']['norm_bound']),'conditional cover check')
            out['cover_norm_conditional_on_fibre_receipts'] = str(norm)
    elif not args.upper_only:
        out['global']=lower_full(w['lower'],args.workers)
    print(json.dumps(out,indent=2),flush=True)
    print(f'Verified in {perf_counter()-start:.3f} seconds',flush=True)


if __name__=='__main__':
    main()
