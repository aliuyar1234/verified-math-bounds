"""Replay a finite-angular-mode witness, with the original integer radial and composition recurrences."""

import argparse
import base64, json, math, os, shlex, subprocess, tempfile, zlib
from fractions import Fraction as F
from pathlib import Path

import verify_r3 as V

# Frozen dyadic data: endpoints in units of 1/1024, central Fourier
# coefficients in units of 1/65536, and signed shifts in units of 1/32768.
DATA = (
    "c-o}B3z8%`vSYg;4-x)9Yq>J}-^M5o)FU&i^Aq9zo^(&%>MW9OMk7_BP~iXmuRQ8~^z)eevDf3yN3G*gdw<l~9(C9FpUb0_`)KVv"
    "+Sre_)}x*I=q3Ks#-oq^=qvtn`eT&#7%l!Y;y<fC#;K24;y>}vX8g0c;y>~CR*C<_zq`hKtQG$`F?%_W-R@)0`q;ZY_8pH?*W>j2"
    "I5E~a<8jM=++Jdt{c-nx)DnZ&(qh$R-1x5@YcDtcRAcm7XZ*SvKdZKwu(tR&Yl|ORwf@>`{Iedbs$D;GXsFTkU-4_|i0R`I#9y8("
    "{<Wzmvoyep-(R=J+avz+j-Oah{JwhD(8G$!@0{_-;;*z43vIQ;6RYvlTl{}|j`6>C{SPCCZ!>;(n^zB3|8-(j?Z%JkRWGKG_2@eW"
    "U3HBA_xQhfU;q05*PMO*{qMv;{~D#Y9Oxtd^xjbMTym)R(|beR^&IN1H;1aR*K#cV@y)?vgFXj~Ki2mKyPd&i3>JTUZ?M+Zb1?n!"
    "oxwh8Y}E5PTKuuSIohqCqs1TJ9IZD$wxKQC-yUtQ&(Y$K{ms$N{Twa+_~vM%`MLGShyFO;87&U#IX*{=Kh8Hti=$klwHPh__~vM{"
    "mFH;u@y*eucSw!V;*a~C(Ry5D>vOdD<9TnimA^Fpj}-_1eRDMb(m2;X^vC+n>Gl!Z!#|bb;*YhyH{AAbjez1~$8W9e&EfLL?ifx#"
    "_N}jLK6d_C4W}PF-W%@ZkBzHAf2?nP5wXquwMNMEar9&No5T5YjcDmZf2`-d;jT}nIDS9$$NJVbj#w`ODGe8&KQUF+>G#ffK87`p"
    "{-|-^81E?b^w!g{tUv2HzA>Ug*vSitC-=dhwQt@W(YI{8+7JG$js3=mRWY@LimH(!qJHRLcz4LfXHpgPM6~_r@4f3dq9T6gQ>l6<"
    "3Z!(yy)$IQ_{~9M)ksQ+h|%60a<PS~_F{`9p}+USmDIFLlvbG`l8XN3>meZ|A1E5B$GaKz{UH}Sy=W8lNUFx0uV*TU^D6ZSmCp@D"
    "mTwHH)4zL_deI|ZcVxhC4H;+b*j}Z6@7U!L$=<s|>M3eSy%nuBa`(4}jH6BYx`yP@juQF%dqc)aG`Chcu1=!4r!a?ihHT_rjUk<Q"
    "#VX%;mhtd(XRYB?>Wu?XG(}Xe4;kP166O&@>W#0XgYLZ{b??{1kb2`gHfnrKZx2amF^;}*P?+-GkVELmWk`MFTOdz=Z^$XEWiq5*"
    "k8qd06a&6K<PvgI8B(w3L|VJ=dqXOY0;v%G6+^~*KkdCCk5B=&x)xV&+(UW-Zwx6c>n=9Y*6X>kDbIOt$ST;2O|*6L3Z1)3-QF0o"
    "#gL;gq|UU`6&1cWq;NT(M4MA2Hl>cFcZM7hn^wN@c%pHN2n8%}{&K~;gU=@}#~5=6<(!JLUmsIIB<YPX&KOhRrS9~1#yrL~H73WM"
    "?jr?A?~JL~eDd3;o@Z006NlW#etpa#EX-f!)bngt7+`sC%-HabjK<XS>^e=91H3w>PKnr_efhU*dkR~xN|nzWW5)g*h2K8(JV)H>"
    "RiMiG6Cn77F=H={!Ja3~8nL;mg4cJ(jC^NsKdOQdV{RewPGepkQ}BA_b5|VP6c*QbAn%MBFQ!f3miomlP7+lNoXNaAsNmJhW)e=="
    "=1~Qrzd2~^rbW`C(nj2Nig5Hz)%wPuLscLisWxU?F`()j?+qIJY5Vff7t|INm;L6Tv7t7Btbo$EnY)WxWL_^18mH6VJX0mrZO7ND"
    "D%0zO>a?t?{qRhc1GiHYMN}trFAv&Osv}-fe%Vg!d!7I94H|F%P@)(`KmSB*Q;9>z8-vE%znw6wxE!E5+HzX=@}Tkdua8n)#_ei5"
    "I7fP8(EI3xbgL_BX!okvx124$I%sUkUdCcj<pxDTO091W+GEf&7?gl7W@)-bbwj^2sBX6L=oQqfE2{6caQ{1Je0k6ngA#=IqY_Eg"
    "MF39q#~RZY20f1+At-|?ld05QJE`c)gC12zyS7x{)J6sR^+PiH`k*ZaB_iz#awCeUx?A5IG+tD%Y$?U0JvOR}&E&YR4;nA3bD;F4"
    "7u6O0Ih=ZNP~q6|qB>YzUwTn`vO>Z>{#?cT_n;Bob={*esMgnYsy2f2cLt3YrI<v6>P0E)i~EIK_w_;JMNMFguHdYXt5ds>?Y=%}"
    "yr?-nC?!ngW;*#JLVbNu0iK}AU7=K;kv}zo8u6+2mj=~g6bEv|xE@t!-_nV4FG=qkql%TX`T9GVPaG*-$Mk!n&PU&sQ3cF*Rl_=0"
    ">wRa`SlXT*RoiMeje5z^UmrD=+4p5s0rl}!iLkRs(_b6aaKD&79#v~SMdwT>Q-5RB807eEDW-^9AYR|#FnDRykLqECefxC@ZSCi1"
    "*iFJd-WWDs_MO_XLfRu+jkne(pV>RZYLt6DtX6xe259r{SBF)gA7|4jB&iL2r|`k?l;0XQ7FD)~6?LFQGVD9?zBO$8+lErwX0@k6"
    "EmQvf#<21G;|3TEtHEmAf<#5J>Oa+R{xvSOka)QD>O$ml8H!?v3&nPOXWV$Yk@_<(G>-^ml))>Ne`j1hMTZ(9!o|2lwVWa9$9v<("
    "^X)*=O*doYg%u{CV1if2rG6Fb8XYL84gLHs!i!iEaaXRl29DjY8j%LpKG2so6v+v5duQM{7{(yyY`V_|q)4rOmNy6PF%I#3;{m|3"
    ")Ul&`{?&oWhE|LNtlpG*$0VX}cF=?O29A$;0u(f5%0t9}v7z5Q_B#VFEwHdFbPL5K@f|8=il6fGz)E7`jvUKJJ73!>8u*Ih^X9;@"
    "-4<E1KIIr#8~bk1gtrEc#~C51UY_dRF>r(=R6v(czLy48mK1UA*jt};<=)tF;!~fGhyUKdakiNiQz?t=cs4Ll;w8Q{aBP5amcBgT"
    "nAi~a0k3VX$9;8Ru?OO#8@KR`muf?27Wm9U7~UH=9>pCzV~+U~SCYbZp$u;gd{tH^_^X`rHy*=OEV1kB11BMM3Z2lv+Q&Dx$<!yk"
    "yHBatM~>}PwywM?D!?p}yiR@7d%ildO0U$RV&hhw7P?ns<ai|WYUKUy$ni8P1dggBd5U|!^nJ&7ql2owKJtEW1jWc=Q%&96DsT&d"
    "czxteaY|nsPeU{D5sG~%7^1efMvkq}IO8ZPahr%UFD&BqktwKceaJiw%4%vtSjrE?S$k{b2q(aYR=hja6_tPJ0{DnSUx&(TBP)B2"
    "9}korBkTN}UH88}!CT)QInK*L=~mHkjI64GkR!3h$2%i;kz~OlR2BW860r{SyVpl<E@Q>WaH@;SnG~IM9|}}>bL2SW7dT&0VFT`*"
    "3JH-{L$`c!Xc!DSG(`c4p@~}J^=%HT*oAKn9Xoo#jwqaV3N&_0jDZv2rJ)-Yt~il_zKR0S_yrLZ>EIL4prQNgLyNRSOi%>R@(Z>L"
    "UzaoBg`owYYUp^42VlAAwN904_9})P-Wz&B)@Id}qEOsfn<|hB0q51BsZ!}CAzc;mA)>@s>4r#B_ZvfNYsCWRRlmi!oJ=Pk#)g&D"
    "XxjStZ4KvZLr>jO>c6^&5H#+w0})T?XnA#L?ON5v)Qc5Ei>WeiY`z1VRdD88L(@2>Tswx=4pDq_;EAd=t-d<+riP^kE43;Kbop3{"
    "a1Mk-;igItUmjX#Gn|W|uC*9?i^M&R9grcvG&H5B7*$7h46PFUQjDX04t$`U|Ju+1kC6fifQg}L+)|KpPBDV;;?N_9jyKq8{=0fW"
    "OHs~&8aMn=y)<;E#1n6@Z(gImy`_4`HFa~b^S?VZZyx-(YQdG)2w|p0vc)8-`@cD~z7_?MF|=6pT^uL&bz}nC`SYcroBN;?*u>Dv"
    "EMn-07p@8dRdo9O>d?TwaE$dpQ~-|LEgr&!S)ls(d1q*)7fV#$aW(~KWkWmj{?~`5U=>lv;&?hrxD>ZPu4<0T{Ixw_8(MV>K|bs9"
    "Km^Lf!->}j*Oij-OG8iS;DW5z9@>Gb;72-3+pE+6#wJ=Xk1g<M3w0i+Gj@C`5#CTHUhJaR#@-Z&B6{pPMGpD>66dNwM^_=WzdE+="
    "Rpt4IbM*j9DB_9OiLAQ6F}9AVMQo}s^1!$g+oKjv*0?V_1g}@e7G!>pp0_%jKbB&iTJ#BtM4_GZ(%2MBw%Vx0_8I#y_EL`uG>Yrj"
    "{leG_vVV^iZfKK3;nT-b)Ke>HTqM1E-LH*J5h>QK_#nn!j4eV@ZJA-~b-y+?Rg@lMt7bdY9QLt`LU%}I%CYrIe#<fV=h!+;u3FZ`"
    "eH?o*ws>GVT0cbIAU}O+Y+Wbu!*}B@QzRT?U#%O)YV3Etk~hYVsNL7jZeT)P>!v&$|5QKawXp@d#YMUKfQAaCF*dM5fg0K$Cf<E}"
    ">`mXri1=~)5?(40Z)L(2N{jxapZ40=)N5vpEiHn`thM1(C#s6B$cpvTUK?9@VVuxg&}ob<uJu->q&BFS-9N3CR|W@xi_dxs|Bk_x"
    "S#L2j=qmc4xN}|}Tvyvr5~lnn9*vGBZJnwh|3l@NSza6b(4ZnN>Rtpsi_d4o6t!KN%M0_@`qJRp${aafBec@@GvU0}XBOLX@c#w>"
    "{y91*d+fx$7#$Ar)UDaghAb@L)zS5R#(UhyYgajZixwK`!h~zdUr`zUmC+YKzIt3W`qb61BPtYg7k*^nue>z+rJpBmp2$*Jy9lf?"
    "`cX^nK2AFc5MLY}<UQW%Wy?$fUR#PG70#R}Gn3NkcSjez^;m$}kx&+PyF@=?bV1Kaos6%yzCOCXrFht<@S#q9l^fNNp`cS-bojI5"
    "h0&}3-5K}VsT?vWDr_!)3Xdd;<Bj2g<FDjcG!X5*@s5Y2Qbs0=^NryJoK$s6i~l<4Ta1@1n)Weok?yAW8?Oz&fTCk~K|q6|+Yy5^"
    "GB*We+N-23kMaHCD@#)=`|*XU9U8-{VS)Zw9rfG2gs%;6=s1SoiW#Y%9wVD%9Zj&|8^bH*iEH8v!Wh~uj<V${g#@t%>Dj9Lwc)At"
    "#%4beAZd6VVFytYYDOY_sZ;2+;Tykv#&LMmULV8L($EHaJq6O=W1B_#+VB9g@o*+c2yE{o7G337R$4|k)~mw<&c?%0jU<K_fOwSr"
    "Mw(0Z)E^MQ?{66t{~liZKIS+A@Z*9N0B}_5s7mp~vwH}rY~_{VI}dio$cN(dQ10<@q-azZ?Tu^Eq4x6d)ZF9DQQKe)uQP~UR2LNC"
    "t(hUSertGXu`oVl0iDPP*sm*2J5mNf+bPD6sqf3<4;ua?b9JD~52%f2(kalOqRq#3cj$}b(=!lzQvhp>PXTX<F1|^rB4U7<`FjS("
    "7sgi}7CZY~l{5#`$)jMcZW?0apK|NIHokTx_?+N5J)g$z+!aMF#fCAT4r<|qzo~_MVf+n}77tlPR5(vDzVgbW3gQs%Lp#u`;|m0g"
    "t#c7B81R)(T<;bGBUPbP`QikN-Lc~6ybb741*4ci_sSVepxQMhh{t|yf(A$x|1b9<sm{4VmVm|vcnXmIOB3t|@J0-EJ9mq2_n2Vl"
    "6+q}4*?ic}s}q3D)R<uNjtgbm_^9hG@R%e7SAR@UzdeCAQJe%<8QdCV$T75Z-hh1PLM~72-}B80z^T}RBJ5oCGsgsq6fT+mC7D(#"
    "N5!tZIDy#JA4^#E<eUSXxPm|GU4-ihWk3pkWrpl?-SJ;{Qk$uQRIVsPRT?WFYFMt#t-P<!pgf{V{cZ9aEH9&G)>4agrs%qi8SaZS"
    "EK3pHUHA>Eh20isU@ItDsr=2I++Uf2v%r`_%%DD(NTc<pJMGO-_#`Mu4P!ihSK9l+41~>b&D;Y*A}z$2;ixB@P(WuZMFG=kzCA_t"
    "$0Qv39-){+JerTI45k%2sI?4p_+OtwxkY5>_o~1Et2m~J)4S2Et4O<o|L*TkF|EcRxL9xD3iyvHv~{i`$Y$b^hBo90)8?fqg!1UJ"
    "FEp=@!iJh#ed3Carkc48A-*<8_gAZ0e9WQzu3xs)QUw>no*GmuuvvL|4$wh;UPbKFm_s4))tTF9Pn(N82O2f)0N<TMP!-vvHf1B%"
    "yc|)|2y0DHyAu5h=+a-GL(x|m6gGHP+Co=vs5M9<YJ>;AFjHxKcaA(Cq~2Kz)y;^&^gcugXbqZ<iXXrX6aLS)=2$t0qEv0Lq7OUf"
    "(BXTJx+hgvRZU#sJ+$kW=2+PmE*;b&I`rxiUj4XN{Zjy3;@wu?9WZykJ;xT7rD&cx*t_}#F^5`9>8w)ZNuRE+@K@(h#3}{Yg6>~G"
    "hC+q!G_sYYvt)DlLgxAQBzY8_$qk}xx*w#lN>QP56qj5T($e1j%}LsG5(){NCQIF{@#?`{bsRV0*2IZ$X@MPnQ)&F$B#;yy9DRr5"
    "Wb5RO1PJ&<JGP-jK$rJ{y9JBryOT(8g#7<7iAs0z8t8A=hu_c)Spuzekj<HswC_(soT)?Wh`ZG{MZqG5QA5vYZRAvF53l=$N%Sg-"
    ")HI1=&6uP!Nk`3>cOn8I1n&b8X#Niz{I6LW8q5((F^fRYp5(JG?bXRkQCDXn*JPIUtyxaaLTjT+Kt+*yU$Bhg=8`<I-im^+mYni>"
    "zcEXF&eDCnUJ6Zxvun{ZUlc?)6|_H8i_%W`(53RyEW-!vr3|M#JZ72Z)D?P4DZYq-M}Zzb(rdFoiPS7~828mZ3%`Xjqqr>mi1p$u"
    "+W$0iGRtBXnzzd;YGoBbqMfa(T5L90O8Z;0TnB24t5C6yK!nw&-~NIjQizqNyRp^o*<P7NpBa}Sv+(xWS8)u)$J1QkRE)<T>Kn5t"
    "JVF0^@b;%aeV&t&{|IJ|PJig?1Rmd><)qd_(KT3wy2muMm6yYhIm8+|&??+@v^Bpq4S}tYBJL7m`^o2TmB1o?NmG63L;pozlpY@Q"
    "^e@k2zP^G(P{yKDt)j}_Ei1;!)($0dH8?BI+a^1`FpqErUWOFcW7Fwm7O_Y3@Ou<e93^%7VwJY6m*=6Nie}IjI@VFWsS3s=T|w*-"
    "Z)5?8LW8>Bo2Sy>$30aGIr<T8ypQI_Tm2q2g$j|=r>YnM;?fKAbYE54#F|HpfDTj~C!BuIozUR*I~siW7v~wNw^0!IMQp5hXeqVw"
    "dlbZoaAPR#TJ*Dgf1>yq*RNft!Byjb?^N#MFcpyxs8RQtP$F?+%J(Nqfuh3tsaY3s)q3x#S*nRTScoWP$8GrR`u_p*|2dIVMbIr("
    "0^8^`>D{uUonN#7EJQFHZq0Xf<l7S+oES8$I2AN*bdb~dC;XyI6F~OQt6jf;f1*y*O<$dkQHh=sM$zCZ=FC*fdnISa1;Q=-gQCON"
    "XBx~TC8gAST{tux$f5ib(E+*xt)+(enr;2_$4vDbGgV*6I(sye%4xkdv%vXHI&MW;rd?i;ki7vwCcZqA+cB+(B9dEeQVm_b!UU{}"
    "5IQgMN|Cnt-he(8i~ROXUHK~=>DmygXU0sMowxJ@T6a3KADz#&R@hWA)%@;MiZq~c7xHQDBVJBS#gFn?t|oS#o2tQd27hm=N$5`?"
    "P?3@&YKy6Sv~K?triy7qy3_*TTD>xr5@+7BQlR(=`l7&0W2%Vnx*wamKd2Dt+a4AW`u0=`Z+L*ZIwBg;aa1Tza(m<%SftWmhDWm`"
    "?suljq$xgM{#6}wwH=9a$A{`IIZ<0Fj#nNX+Cl6gNWsgsif>Fsc1YvE!dHc?j^2=p7fMHW3l3sugCtMuyHjl|WKFaEaqkduwHLoD"
    "u?70@FRZCUAnN|G+R+!MYM)cZ7fj@+ZnikXHAGy1Y!pGx-CCjAlV}ql18}}R)kpnlu7RsYjG^LD9Dwoy;8Ksdq$ZF8)<fzLC8Yse"
    "b>82a>p11%g^Q~Y|0N=H1S<Sep4;SsNg%E(brtf!BWJGuy}1@vL6VEsGt?=+BKU&;qx`9>sIJdU@)WQ~hFMwnJ98~(ijsNb*(421"
    "9gPQGM4a$af&nq1E0%jr-B+%Ce}ArP$)BnMdi*$b@3u4i#m39*i!({-@@T0CFkJ{g-<b<qS$Uv>5$_zYB0ocS(<s1*9GZ8hqoToK"
    "85UKpFU+Mlh`n(D=y-+(f#Qf1p&OAioneR`YLi%;^P6+ISGb*>BHa<XsI1dA9HJ(EXZ&1u42fqu?5U%~zP0};j{Ie=?YYLoA(Eb+"
    "Xm0wJ-3}L-lazP7Phw3zK$e+atv~1b5z+j8vWAcu{6%P8F`2TQwu^s^)M((7SMj|Dy=~xmVAR*x;CCjIq7nDrfMO?<v(c@oCwFu-"
    "`CLJIK&MlOr`22l`p#@X^pdDUkptXQmr7ecB^MrIJjbrPgj;Q!w$)b7*1j{Ft|lIv*orY51i3}5(<JNE-PR-Xv4NoBF_-DPvmK|+"
    "YNCMmz}~;o8^M!H`vRpH_9GG@yxw@PJC&a6S7$S;dRm!{&LM#Z(yZ4BGM7blqy$KnrHX=Lk$5#(HbcQL%r-O3oM_LNtNlOyeW{c%"
    "N@16%{hntKIm&iTn+nf2W?ST+o!eiYJ@Lt@+S1aAKuPK-oR0d)vGq_`yc4%=-=9qmX^nGFzYW101Z4Gzp?kzmR0NJskMhCoV)wUZ"
    "y9No=vchj$`fa+em!WaFEQpg&ih_yKsO~Q~E_{=Kd}FqgT66q1sT2$-4$U`8S9{K=+|`n!o0j!!kb-)DX|`cutUBo-AL=-28E>e3"
    "JPZ;^n+|HMNcU$N3?2W4H~&7{O?5iX+M@D?yh&m<4#bYI6kL%ixNFk!pbITQ(eKQrP_3kH-KKp^%N4CmeUp6Bs?7{Ei`cRVPRJ+?"
    "{@@~V|JHQXedms=MG%VDB=EK&6&A;%1g-!aA{VTdp@_R2HjWTX=IdXWZ~Qc0v!EA=n0ADYW?(19LUGk}LOc~x0oq%Ns0(AHC+Ms5"
    "RU;Ql!a1TOIuK_jZjOi@DcF;Y60Z_5WB50*k8c*Df6Q0^IA8r~zW!9*<M*ki5@)n-)yC1-g(eRNtMn-}>qe_8ZZL3vbHb4sIbfym"
    "Z&^X=Yp`x`7s)g(Tz<Y<#5&FElzoi~p6^W9JYg*v+;0_k>41+3ed#FI7{eUm35(X|do|_2V5NRx!uFhSri>pqnIf&2P$Wf+Dq}*~"
    ")D8QxEc96DI~eA$0N;Ic!h{2;heldGMH%2?D8A^_C=jP6fu61>!iHVUHyI93&oAJ}-zMxvQvd}Vhfqk9Xe(9%y2mBdH;=tD;-9-a"
    "A<0~zY&xmFGU4=uWHPZt>l<Cz+3d!W_BKb|Q3URC4PAWoCy64UZQq=b>s!)o?xobhp}0M!$k?H4!s#x~uC73Lxtm1e3d`3g9L87F"
    "zt!x!AxuMh|1qI=saPUIL^BzEC^{m97$#;-7h8<2es#v0zywE}IFA*p$e7WgpQ2m$#(|$8o}pF*h!}#azCB}0e1iRRuzgkHxa#qz"
    "ugdkXaD*f<NmA6EVC|n}_pka3T=TaXr}3Tmmj{2K`aa1S>fxgy?nK5)A!o-MmsWHL6w?9T7iYAVHXoTzFv1qOl*F~L_>Fv>U7WpP"
    "s>F#ef__YC?pZnM+K=q(GrHlh^1ac9s>M(Jx=6&_G@@^E9MVDczi-09mK>~=er4@DGxF$^^blZD;ie-g4m&FtppL~aQIxoEwj#jD"
    "S{7HR?Fr@hYW&-j*}|vaL7sKtdR#;${7DS`m~r{RV!*0WNXNKj2tTs*yuzjKU!C$;F<}5pNfASk@6eRMNki?#Rwar5RlPyzo?ep*"
    "l=zmfPT3#XL~&D)5zI?FCGK1uXLW({p(Z&CdrUN3#5ojs3EW3G-74|lm~uX)8X@B=Rnc5}uymJIh~rZ#=L+uC#{&H@i2yqTmhpsn"
    "{ypV2;5B(&462R>CH0FeL(g2=o}6n<n(d<h(2oG|YNyZK{MM8$v77Q7w2D!pDV+q1&OaHyNyYtajAV<8_iEEOddrmUPg8PV$6v5o"
    "`E*DqWi<WYa<x|Pm2^-@<dK)0%`2i&0?F9pBKuD7yJhg_t8?<N2vg+$rjtglqN`$g5p(KyQvPYezi+V)?xRw3EWX+I<NTZj|8>sl"
    "enu$(p?qU?C8Zt9ZG%eJG^d-N;{_w?p#m!z&&kXEd~Z&I)n)O)rdurjFG1rKG4hyGzmr6{>2Y4ncf}n%%Ne@?-utCFuiHqj;iO4x"
    "J1tymgJrp%HH1rA3%-f8a_LNN>D{24&AmonnG>{1tsf3qAM`V}${vDqRSjFlaagq=R;Z*(2jH;t6!|nRFXi8Jwx8xi^+H{+yfFbb"
    "OSRRQlQ%UKU`_30`v%=Zlk~OoL&UkGCnNhaNv{8xbb!&RJ~#pEl-NgVAgXwEU2klDsFJv*jO&u_D6lK`D)*ND>ZH}`@5`~4^%Wb<"
    "?z<2k*urI~cge2OR8DK5c&oTTAN9Rlh47KTHSIFOHEHu!E4Ccww0o;}lF+z0b?-E;O-W9C2uroQL~+-7>p5@#(!9%Em`5^T>``?l"
    "Y^8D$gK@`=i_{xu2d+qk9tlxjfRf7Kx=?IdKeOn+&T9zIcecJD`$9=>40)SK={S{i)6Hd2SmJ%fTAfdiig@xf&FR_~=AF-Z2_!{-"
    "<%}h)i@jSUas})@OKj*#J6aobDI6HFJ8di!hV|s^etq8Keo>W*Q6W^dHs)2XUR-vH>ol%~&E64nrkdPeo&`+RS!Z%=bKds%c`c9+"
    "st8uVlT-@3CsJe=2y%+DJ2yAI-fDg7Q$CUquwC4+VBr4Ryo%FPPZKH1#<dv-WBlK70TG9@*$+|=;t5tq*X=y(jn%f2_sjEkAV#uE"
    "Si$@vb$INpc7Q^Qm~zs1l85Cfv#CU8f@aa?R)n$As1H?`@%MSx=e*Y%A<JH0+8<jP+bWw=8Nv2>5qz9$rmBcQ#737m^xtH;{+xLK"
    "XWp8qSI*nOIvX;p`?+(r-fYavcZ3teyvu5Tu$itKY_oXRY>a6I)X#Z8>Ypb@(#dVCx*9Obqhhcx8=6GBTHupZoEkzT!3TvwbD6a5"
    "mYaKMQTyt|!ws%FL3oFB2^}PC%VNjkkG0T_Y+!R77>Zn*qu0XW(_IO^UzvFF*J*tf%*P7!iA1zQk!+=5tEw+3nl>EUDbnkJ%UYPb"
    "#`WpL7MuT=*uZ38?uk_vZj}!3E)fvpM>?QHM;zoT4shrjs&QlK;VX+{KuD+QWAhm$|9R%c-=|wP9vIS|v2V3>y!VP@<T(kL$pj=x"
    "S*b8eox>cZ>5gauf$z+G+()Y?2Btw9$5AhMoZAE=b5RRJ{A25M5hg(MDRLu9esB~mHZZS$o4Mu8o0amAhpIm`dZJdT93f`rrk(Ty"
    ";Aj9Jv=UOPy_<eu?FgD_+jHji4A%cJ^I>MSwQi%De7Q|0Sj;Syuwoj=)XQCzvFs|=oybOx*NjBdK`a(@dnVI=o*CvUad$OvD|~YU"
    "bgqSEnHum*=T}T&5{riLro*$cB0<q69>rOrH$SEkpf69|vSC+nnITUlxQ7_J@QfqsLfE8OvIFH2MH&j&NqYCBZZJ&7t)zG3Z&P1B"
    "gVCR@yb%;EYk%rj3-XDn0ePm<%!S;4y8s6S8<O6dhQQdTBQc?`Ox>~<iE~k+Fq~o=M(|ZyU(9rl9gl9W-pfT11qC$oDjX_a+ZzC>"
    "jIU0;vi(=8WgKYw?KN^f9oE%VL}_L&SSh`@R<zwm*|{=qrG-|EJ1c~oe@|WAxnxxr2@UYwDz3XwH;apg@&8Iwn7Ry{Wt?|6E+@x<"
    "o3*GdYx&2yoiQ2l^9i7fk)z}Y2%-U62l#E=l_pOuNr|mRr=xBZYQ-NSjdh}91OOMPW4F4<eTMjdo88`(gz*hm;`01{ug>Qgd5dRP"
    "J-|W>s!ddq=S|&xJD9S<_c5fiJ$wJ#?Db(Cb2lz(Hb-2-R_oQTirJfeyoJ^8l-*Rdz;Zdu4k!)bIiysL?);d&{bu(5oZZaK+WbN-"
    "?+PKQUWpdXduU0pSgTP;2%HEF2_5CkRe(cWy0Ub0GO7E@^x26hW&;wiO^Iv0l7)!rIj$_|dfd*e1D~u!;2q@h=I{l~5CG;f{rdCt"
    "=CC&NDlwAn$S<%3^gymMn|XH%Y$|X7@9t!NR)!a1jMFKV^I`mOW#92vreAKh;++bn+uj300@Upr)5C~ZD3$`jbPKJ}F&0;#g^bjF"
    "p`W0gc(P#_<+;C2Z;C&xm0@W4*blMLqb}#0i)KkoFDV32irz79-?ZKdy(XreZjaoJf=IJq{{HRs?bqoci*1XW8rBkjHPWyy1?gp1"
    "6U6h-_3WfaL|F$nmSbUW#@N>XYp(SFWqPxUY1(XVBb0I5wW0w1PdaSlkacx@$cv-^X9^puhy#j=&(TNCk)D=q3}t*}dY_KU)=^^|"
    "(wm@ca-}q_y%f_I^R6U;&TT}IHIh;V#RBvxmnq_7Hx#2O<^r5QO+Rw_?vDkwM4ytsZHPXp^Ik~uyaQNQZtW6xC$dMUg=Qk9XvNmC"
    "Zu(O-Halg>j<i>Pn!f%r{j@l1x&!N-(%sxq_ALqz=k3?OUP6^LEOe644TWFdMs;}SK0Td+$I181$o==z^Ep|+_1H&Pu=vIJtD*{^"
    "@@ULT&=glq+`{-n_DNA$pRB41#!ZF$3hfgTQk;XYuS}0BrtyC<?yvbUIuDE9dR(tGImKNQd8^&jBq~I;i+(Y6<0D|^ZnzFsu9VoK"
    "iR*9kr&Me6(sga4q~2Agi21qj3>_^+*t=U7Nr&2TPn4bz&qR1IEo=+mT*u(~`vR^PfN0_acNb~?&^D$sNbg^@p$Mvd^vDHg%LX%6"
    "poU^(rV-+u&c?eN&#ra$x*Z!F(~sY*U_Oi?qx!nsv8}BZL&6d&S^==-b=^N+K~>PrPEq^pwP%2I9_@8nKU>8BM5JF{Ec5l7CG_VK"
    "QXDoLx+NSG1NbD=5pcNq%P_w~s*QA?^-YervKR3o(vDXB?C#peM%=?$+n<*J_v~8eRoiA-TnJ8o49F>X0f3Mz5yvFHglVnb%@J)%"
    "2x)*%P<LddbX_;kG(+w`uAvnR!glxd>8P(*VRRKZS{3m-*3b;&$0U2Y;!^2j@`M6m5rjV3M5St4X0_JM60q^>8d@R;pfeVZRUQdj"
    "r6#D@2NL>#&F3tyL7(K}O(|GuWj;CY0BQ6fyY1<KVkp10$lyQM;6^pxBt%&xio5s(t?HzUHGl|i{q7CO(N(K%)=3tMuw3ZdX_KtK"
    "mzl0h>-Xn1Jmb(Gi)d8BY0;+1Zl{)UAG(*S0Hb-hfMOA`M>dIYml%E{_^eQOSE?>!Z>E%GqdVk8=&y^gz3s56Eaec1<5~2$rx*!~"
    ";Md2e6YqZGEYU9$LK)EN*PbrSIZ>2t#x`wc+do<t;Qy?`8rG1dEN-ihnS@Z$HFxAxxnDW2R?+M=Hn6uqpi8){dyN#4gS1Hy*{wT*"
    "ifq!?d=md{6%Hl_eaPNZ+6pdm^vMfZ?954#YfIi_b3zYAE6v+buoN71<>yAK5jG^{AxScScK>A+lNvWY^+*?yD{&<AMmFClh2e_$"
    "@V+?lspQd`Ipq^gXe)rZHAXdJL?WFm-M_BFie58meKe{MnzKzv<P$j@SHsDV`mXlPBSmmaw%NqTi<_YgEDX(6z=>&*{bs`LZ<mpd"
    "JnoTD#gxW5%PbL|DK3qFrjz@0c!pc`rz0wJECZu$(@Ba19*2d5TcTwMgH2z~&0a|7Kg;O33_=f=s__{gmQk(zsf*4LFJE`q@qD{O"
    "uE04|SZnLugqLf>mq8<Vv6BE*jq5z7{b3ozSmb@zm1Ko3_ynksOpAASf4q3pGO#hJ?uh!^IN#L7;fEweN6H%#_-)B(Oo^`MgvJI="
    "H`h@=L+Q_TC|-9T=ELeZm86oJf?Y@+f2s-p${CN%@DxC_QQSear9^9OE;nM}-iDHhGaL7;{b?Q6z;MrQR)r=qJH!b`HzM_pSO=l~"
    "mXO)ud>S31lnZN;to1vM;r&%z3t7eUBE?w`mlS`ukZQ>b<;&HsIMj($bgy>Mr7b#wT0Ifh@-{NLjVM5&NF%eVy8ez`=SJeiC+UE@"
    "INRA7a{kXs){m8Bp;!`3lTWRu<TNhC@oB1bwjI=L73xp7;pX7q=*b>e*Z2qRBKGoA0rx;H8U7%+ZR&4VVu6mH#p9Ok^isg7ooicU"
    "*7!8U#@NTtTnzIAqjyl%B<AM&!SY4ac{7L=yU`2cB&6GisJ8#CWaLVkIn>_!#os@QQ8qf4{8k*II%oDt!wHlp@t47|d>VF@7-T7y"
    "&FVhAmVp3WkvP9(9QZ#gF?p=nMVXI6Q75Xpip%*hhq_kd!|AwNC24Z%?jWX6jj}D5D3!fKq13?vKwWvV1a_n*J)^<Dt;GEtxb&bu"
    "B!9eqxVqF(*<}efci#L<XUVjeZlgxWX)Xb?QT#J7pKhqH9YU+=G7*=yLsB1TKP|<`yb3BNsM&L#y4=WHRF^sJYe>Muq-_$zg_TP$"
    "A*~jQQ`LZpUTX)xrbgSLc#y0tWAXE+r4R@?Pcu7IV!g|?DcCq_V6N~@hy9Es*f9BQw3I2~TySL6X?8UQd^^WfO}(3;Fr9o$XP{8e"
    "Axv8TT?+WEPF0sJNJ|yIT!dD2Gh>}lktq@StO~jL#qoijMF_0T)2uhNfY$X*Q-eCLiCW3*y23gVG2ee&3;w}Y0jAl$q-vEekPo^f"
    ";u1Lcy^)e^eNAWky4H2z20pb3R&?$pRMRbdnrX34XpiQA@%-;%3~x6CDG8`5u=BD4YNY{dG#Z>CHsLLy#i;(Y@x?wmbu5mx(P2|$"
    "w5D9Si#78rw3FhGbR?*Lf4>;Vwz}$#7rT2)!&P|ekyL0gnrUvgLT~AQ97vEulDyU%sdkN_fV9+@0iWWU<EFcQTi*fZK>6=t99wHO"
    "wvBfFI9+_Ba5ec~x;7n&Tzos8R&q-R)iYQv?G~RpS`EUi!g)HSpp!x{;`dGF0XNt2Uw@9;ay8pFM(!vPW?|7bY6$j=I67jKXwF^S"
    "bfB;IT;$2F6h5#MtBCS}b?ZT*p#l!XLvQ98Orzkf{bn_89EKa+A7+Lt_Cy=&B(6ThK#N#`1Fs}~Uf<JQR>f>89D}pBmA);4C8@l&"
    "n>t>)=Z<SJM04Z0n)V~GcIe$v45z%Qr`m1X0$rDjSl!qITI9Nfaz`oXE!L`_2a=ocApQj5Q?y@FFh!`2uPPf;Auh1(Ppj!a5-+VL"
    "HOPu7?&|ecVNH0E9y?7KZ3rw9E!@kA-*}4ygvM9Ma+JwJr`Yn`1}jm1R?-YkuX!1OXzQ2d%+EZq@Fr*Kt!gk72{r^+g?Iys$k0(X"
    "7sWym@1<i+1%$WjfA@ln6FsT20@+zAp~P}(1~ShY_TTyMa*k86`sgV*MhnHI+t~%UI4Zc8m9q|wt~xkRN7|m3ym6{$jPjBA*u?7C"
    "3T%^4yUt$26{*6TmOkYV%W0rk3SJB-3DwfGL#K`dP{q0kC!w7BzC60iE)>Aopg;5JAcIA3yy|{%MD^mGIBPsEjSH!~*Z;1^ETm>$"
    "D(oF-Rnr|yh>l{sGi1CG38*+^Yr2U7uBq%#6w?VDhJjjmTNl|!C0po%b?aAEUO)z)AaFmehdA##OLN|!bmnO?%#F0cyE<8{Af|En"
    "wk*hWRK|=98qrm?&Xc>M)Ke{JE>lpdF$%#Tr!j*=P{OVJxZ01nGfiJ7+e;ZdbTit4ns-3mc!|izstw6HL{RF_NP)}kj@{L{)J=}Y"
    "vDX6JO24WttD4b>>FE5J-rV<dLH(x%xnRIy(_I6kXTMfUcvbAWFhy_p5YJ^?{OD!fPNphMq&w29aQ?LaE+9ILWd#%dcO0Z2YXS88"
    "%YwFZ1j_BC6FX%^aZs`iw4gcg58aUwDCpu^K4_1+mM)>t6z>M`QcqXD<ND4`#a*T|=a0B4Tzc$-(tcXdd@cw-OSZf&JYsycq1ioJ"
    "#OTiLL{OwITy^GbH{u*|nLADp0u{`EzBJ7$1Ql2azgl<zSG4}O?rH*BspEeZWN=-bITtN5%5FMA7#+dSlb$X}g|JVHo3W_y5v5Kv"
    "ct+CGuuD<fm6V6<e^edPHM$Hd@Rx;Ee_4>bQJT{ntf`0py5OZ@`7a^5i2h2RBsPuUvS|~^qYjKaxslY%*C$^+{8|{xDvD6(wBS;;"
    "lXtZ(ReM;5HCFVzOy@Ibr=AE%Bxs1L*c6&b)et_#1So;fSY!Z=bbYKyHk8Y^p8|CgoS`sJw{3}taT0>-^mMjV0oH5BIivlwB<K&?"
    "8$h^xh&15=Aw;yG@h|0GEdYD+Cd^1QX47Z1c`u@hQ$h;XT5R1;DAui0ZI-V>N$AL8IM73NTlt(`QvYR1)KeZ-zjO^x>F2;zoAN*G"
    "OI$Nmi50P(xcmsbxtq$pV)@QLZaU^GZ&T`tDw^@u-M-zp9kUxz`);0Jmc-p<NkZz*6tqYK1c~q!K`y#x)#x!T6$oVA&55mp+f;#h"
    "B#MMUWK-N+mn&jdh+j$k0^Y33*4EA$wq<C~H97dm7}^cVV1%-_A&*p2T~NW404ZhshNPY%n|LoUHV*!v$I3_Qy{1i0SFuL1gLE_g"
    "C$4-)OJP0r2xAl23E|g8nbtzi<1$Z$zgunAG^u`WDj=KNRPbiU<h&n8b4QCJP*bZ#-=@?_@?lv$NW?y$TT<m(wtTKP;d8tP^0ONm"
    "h_F+g`!vHUbRsN=!Xz6P2%V3e+LpZ4Vo}W^8G^ztxyF<=X*UT58mALzrMJh*SoZ;1r~}_&Ei^S<p^5>Xx7&HfvdwARN|`a_h(&}%"
    "3PC!;DxA=nsh_YEyveGaovst<LOzH0)Xy>BKu_Eh>>>vwgt`R`W^bv*@Wl1hRj~I@%es!*4E)Rgygl8%w+S%Q*tS3tPP!?qr%?x<"
    "v_orI3g0OIEd;E{2pS>++ewhf$EzBv7*BU&7lTL;bTrmqmu1kqn+LWn-sUVu7~6CfESS3bND+ib@IUPX9?K#oE5v^aa3efmM=KaS"
    "fKLs#=4po&6m-Z2%*-5SV4dZ4`NGSfsW~MnaMx`HUd&mU79-t2-2h-nbjm+`##Z;jHhuTtFESh*G=?;3wvjMdPs{$vY9j=X5im&O"
    "j_ULcMaJJO%(8z^M<hj(Wx0cLS{+jr2{Qe;fYmB3ZaWvIled_-BoJnlq&n&z=ie9a=-U4_^=mqA)M-@<ap~%becpf7QJphRJg5>|"
    "gbgooGU5~E&#l?&=_1mJJjn76TQKQ>K9-)%a9iP~Cg=uD<$J3nA^<&LK0{9hRy?{=y|R_DLbdJ=AIwHM0|bqjMl5l&fdSQuZ#*Gr"
    "aPY>2AP%%9?OAOyJ?2p@K_fWr+GAY4B?olixQkE>kLIqHW3EnYnCHse;9AXH8O}#J>jXTt<cC;CnY)nGe5wu{PfuS4*tAyGAu$YS"
    "Mf8xF#i&{a+M#vSXD^g0M3e7Qum+z=Nj6LcqMbi2%~muD5M)|26aS;`D={qlQEJzBdtXt+fjl=XlzIfssvAnbPAz8xpgB@2eMrON"
    "Nr>K~4BXu}Cs_oWUJ7M&JaN6Wyd2H5pii7cmCFCj3{9L48Xr(*Y|w%yVxwCWqBz@~sY^Q|&O7K(L+yUuWv#`1Vez9U7PiTWHgM-d"
    "VVMzKR~Faj+AM?!q0&-&Xw>(#0H?oD?LJndQuIyQH^sJyEl#fKF%Mu_fzungsxl?Az5-yL>P62+Bxx&8r~_iyyO-!%W51G~`c|rr"
    "Dy)bDfwVc3ttjsC<J8A+tj(p=l!IP{^CJrI1dP|>_%~sFFQh7vdFZ<N8^j*G@~RCWl>S&JqZsRgMVVq}UflJSX_B~V4%UgTH37Ru"
    "m!y21P)2R!zKugwU&Dd5)~|*61i>pd-FPjD)_^@1#bZmPOjNh$wj08F_UfT$sgg{!(w_pw{k%A<^_99yz&o>gux}U+U0fvsl|s64"
    "!N`jwd$B(~!%t2{v@(u`{l(j>CiPOwoliv`>`D$&BPHYO<u;B7_2xR47pL36jy=r{5=ccir}(0@AQ`N0Y;$r;jLbS-OILL}s<F+!"
    "4RkMh`KYX{jV>h@QspW!vb+%VRhX=eyq^U^=#WAHTy#+Acz)bf#j%hJq%_}v`sg1wdphkb2kQpyKKqrME@TN8Kk+OqQT%A-Lpqk3"
    "W22@IhZs7#F_HXLBhhjdmW-VDV(P`n)#ZiN91^*amK&rxCGPm5LB?NJ^iVvss2NBbaMQDlXQo!C&k?Ekg^C!W1HD;Z-KBU+ba?BC"
    "5&@<%tiRZ)v#>?<!QLO2RtKRSE?*+P2|_j8N@IgomyUIYz{7^Rbm$H3&vO`(88oGJK+=i{XG(o|yqn@5%}+8P*TE_eW$=bh=O0n+"
    "$kpY=HGoJ3DDW@3#wFpcZf5;(IlGFQ(WD<6tJ7|}3dm=7d)?VeZ_2XMximQ_Ira`-M{yq;8TWNadvuc_>i(y03ctug0m2D<LsX03"
    "bvI({<c}aPq5Bb;v<SB!$JY=|ci^59Gt&))MB11?Jw9h3N}o|J?0PuOTwQ$Vx|w*mU@kX#Q4v$t*WCOFI+xdkX`{p>{gLYbnGfrq"
    "+j>dyv{6|x6S#|)in~|j$r)QT7r5~$x%j!O7;W0FwyZ@O4l-uO65^lIaH)Z)RrQ^HaB(SVf%Z@3Cb<s-H?IF_SGw(YS(I1cD1mj="
    "vuuvB^*-YQSMt|x$qlH0QzlcfKvlU+`6igBrKDc)AX6yf6&^dRh-|!UT2Fng8NIU`U2{_=59&UgLvE-0I!rr8x8nHv%vAR|G2~L}"
    "8yCH}y9x??GGoGW?JTdz(r7BBZp#1e^tmgwXC+R97ar)*KnjeeXV5%1LNvEy4iXPieI?#dE)iU}r)M<-yh>_~exmqBhs!)Fp<7ZC"
    ")6%%^Y)`K?ca(lR_EyWjr4`j9G<Wv$ucqQ>VS{V2zQ*ZX-6~;n9nrwD!(wgeoP%`hC0iFsn=PRayKwP>JKjr@J@fXUrpkNULK5QZ"
    "C%je~xm_<@&+d_`l<C@bqPU%3;s6G7H?J5Jl|o{7JGn58Wocou<c3f#uAHi0ad{5J<@rpHDs5<pG~i;zRJuTTZ(9NOBzo$&thm(+"
    "NW-lM+CYT$I<+{~1*&x89UL?J$K7G^5GX^{U96}e=&;8l7vD|p3H9xD8?LEozMJyiEG3^IDPE1x*rrMPn?Qn6tWxv3eyBdHC+lM)"
    "fpC2tbl18l+vE{#9w?1s+g(x>iGIRei7o;6)U1eCnZ$RO@{~>WBD65#tyF=cFOVI(yShdzIoRRz-|l#>NKjZ!5c@AYl&#bz4a0$3"
    "FoAQk)B)GXgphy=Sj~W*E?XUFMAMtl&O|O%YshHycjPF5IE&>$p#<QfAp<}y-u88Jg>jpAqshPbOejq}*7pYPi{KkuZ|FL1mI=^R"
    "0@2n%O!6ySHPg)r&MVqy$}`Bf)mPkZoL^fIkG^Eqh%*}PWn16b1d8vMdNs{R=%H;kHavA2LB-(WBARhA`ubZ+b~y_RtnO)(Y`q0{"
    "P#x<dDAgg8S2?Vjh;}HtQqmURDY9Rw7}sr}9P&%iS1$h^#j%(f;yzFeLvUPJ1p~hn$_OGk8m4Uzg!=l?eoRZsfd@7S6x2oD=dwaO"
    "`nA-_Jetuk^-b_Cii{hdPyDP|eQlhHOkIHwChpqow#)Ud0F~Z!%n}yh?g{waA+_f%O&nTSBPa@qrJ}Ty@4!1vhZ@XLG4^cAPMVX@"
    "gJL06h$UUnt5MP6q-0`@THLE7;D2ywXnoy{mr&37@+-!a#Q8$Pp*SyL_!N;KT{QbW4lA>}1z|h*5^&aBAuPU{;Ovu8aL0CU0fEz<"
    "`*zm;)KjCFJE?)`z!)&#1lo1q`U5kv;qGz_7KmCD<{?A6n$>m&C9Q5|7iae}Go@zFklK2Z8wvQMG9<33tP%njoidW?>r$H%p5kCp"
    "h;6KLlOrlC#Z`VldTADHsh>>>6Tv;(?DT6fEPbKWP$TisDy>pE&1|%Hh)TG}fh@|TA_z^sdpsaX6xm>?m2P<`b@bvU;VED@AMCNS"
    "rfN^F^r=GFTm)EPAYlDs+o$z~{K>hYq=Ln^JW514dnQcRJ$w&B1zj!#LH1Q3j|iC5>S}^J>PTH$@K!$AiDKdrX7Pgk%Qd(KK+Xl%"
    "ykYbJ%CRW4IrjthTjl|^$AvAe1iEtO@WxI1S(KHHjaNh@I4Zj7n^*^9?T&_fwF(ub6D{*n_tq|%W#_|0Ifn+@y+C4c@f5V&(Xnl+"
    "1hty{@0pcX*_b@A4c-#N25RYgm>fVRd4cdGGu~1O3L*G7(Xr<=)9>b;>pJE({y6$fI>+BE(>qhxo0=vL8&?(C1K9~mkd32NKdNv9"
    ";Ux^a3s4w&-jP6Q#Aw5Q94^(_r4?-dTJOPX$V1)u!|uGwKtR(am3;EnmHxD7Gt+>Ls-Li!+`vpBj_h1PQXkf_Q74O~d{p`%_ee(&"
    "O1j!#8^w^T>yhZusxqdc8|=4I+DfTmfl1u07fD{OeZf?;vB*wKWlcS>$ftZ}5<66~@h!>DxlM%A3$iYpWIhcgQ+%#=9YZLUDwJHc"
    "H^?e<EM)#>9+%A`mHL93S@qQ#zCuLMC=`^7w!3a(`9IhmONTpF3K4)C8HSN&jhwxaYbxG93TP)FF}5mZ3<I}XWu@Zx4Z<%vz8QO3"
    "C>XNyh4O^7bwjp{*og5|7~U2Q(Sc`mJ~8VMQ2(GEq65keyo0q;M0L2Mw^Hg!@;mh0`m&sXV1#Z#B$zzzqEd+Dt9`1EWs{-^yfaeg"
    "?yr?4av{rB0=-t870dymAm~f4$(_skUoR+}_|%vjiF{(BkiR9Ksl+iS#Ot94*V*n3k2K6wBI;}C$)#$0&9=a7Y2VOEb>N>A)2Oid"
    "trBTTBSiX%Sk`i3lr}KGs5XH6aV=XsR1p!!ok_78{d1q{MbFDAhXnu|sVgdN#6hi4`>odYYtI|6D9yKjp<+4BkH_%N^OIw~oV?hj"
    "oay*P^-?FyGaJ*Jw!z@>AF+%gZc=sO4wLj$$9sPJ;z-QPNh(;c^QCkxuuWp*qAPh*e|D?Oa-b3S4<gbO%y`uOc{;T$zLHX9gRf4g"
    "4|wd&j!*E_IKu=4fMXq*>Itk8GGJcQDZ|GpQ_+^W&3`~}0!UB&3e@4%8<rd$PJ!x{1=w$#1WgCk=^4!>fNmIC1r5p#9Tq?M-nED&"
    "VUyWoO~SVWt%;*MB~El%A6;C<>%PZV6p@T{@Gub=dZzt=p^<VebHVOs{ZCcI+Fg@ZGc?}=0X=7~4vXHBbp}g$95YhXk3K0zDYkOv"
    "j<8kUhX@2X7N3|7i3RDh<i23c&}z3{r8I0nI)z5j-K9IGSv^W(M%8TG)ocbqX~mw)T#v#8cY-g&P^azERCeudff87SK8px<_Q;T6"
    "k*`H1CX?1bZS@WZHnyDc|Fa0CAQwsxV?p*D2i0dffOL5@ixKHX)@!~wc#SoTkybf4r;`|$>;<Xjy39OU^#G92gSUXNiV9yhO+)<7"
    "n$oy|b?Q|P-ud%5)6{iAf6pjdGM1~D%BG9>x=|U=K=`^qmrhzYtxmpa$@Yjn4rmg17uKXb4=p%dH!&`v_|u(_xF)Ww*B#SMJ2~<m"
    "a-M7YmG-%v8}_!%Eg}vV6=Fg_9k-p`*eOU`mPKi3w!K<J+%|3a!f#XO0hjo`#>&7?jV}PY2!j&~bnD=6$|26eX|U#4&`Tb$L+&KV"
    "7NR=fj?#z1=Jl7R78Yh3>L(f)81{~v&a_$|4!X_UN=5Zn$`-}X&cVxgqU%DBYNbWJpYAe0L6bhT1<{QnFkJY-t20KbGgnSu5&r;;"
    "s)`i9z}>PY0brK3Z-0t`4Xu5U#$aO<H!m5M>IHU@J17{tFN_YZmEM!!i|&DaG>aiN!?)_E1I<AfoNL6vo>d#^F6WRJ-wNpAZXC7L"
    "+9diX3#Os4Kn&X#G1~cL_Kj-bd(Py<qtn;idaWoXsXU}V-5yh%W|Z6b&;X^RRO149Dv3-q*~Jd=Wn%9pxF{}=iT4Cza0sh(3k<SU"
    "1mx={Y^Fu5YAWK9EJ)waCg#h_g{FZ;Y{g30Wjlo+(%t81gMsbqT3n25I-p{pOpv;$GE4eNFYm^QyBdV(y~Rgyx|UmHUZ6e@CG0e7"
    "X->dgCrZesf>kS%#v(?@IMjNVBp1zCB%Np%)<lclm?U!}(7tI}Z$ktVAuO`FVZ{s$1DXVo&0nf`8sn4Nl|oLpf&!cNr4VVr8_DKg"
    "9ic=H7V?H&sV;sfT780NavSUVX&ucwp`6uyE(^g(So?83gZ<UKe)-zO0^*97#)l#|g(UzBq#f06OWTc}XcbTb*)}s*&SUz+a?N1_"
    "Wfuh7_gOz4vLGk}ixZF2Vu3MeH>6K=FIx9W-!939dR2h}uXW%YF(_oEH;k4e3jXJD?6AG|b4P8^ElVU?9GE~#J)d!YtI)b2TB^NY"
    "`6$J?Eqd1iT$<uX3==ODkaxO1VCyuCAi<LNy}G&9c)M{Pf(%}>8L93G!5;3D)gcUfZM&JU<^?{|UZ5c}(^U_f2HVQSAyFsOSXRuZ"
    "5>PGgxDR>^B-&zk49lk=zh|bPkZMfEJ~%T>^+Z^vq9q}`3=pp54u-0QZm(XQQgZ4G@w9xp>NBloJ<?H%J5HD2<|ISaVXbY28O3tH"
    "#oDgbZi8beUssl_4h&Q@7XGTn@C9tcxopH4#m|Sc&PbSXL$tx#bP@?zN`t1LdGw^?f4b&Y@Pf$c6g9fO)73XI9U&KK|4Z&8-qf_o"
    ";-X!t&=I>gI;iB|LKFv`6Mca;!wi-@lpU>Fg9J29c<CviBsEO%x#yKphRg8W=K?*p4!uJ`XW9f}qo$uloY;B|6%1ii<_;;divXHP"
    "Zu@heL|vq4TU3EnsCQ|P4^%Mw!txd7wkGr2L-@Cm7vpSE?R{sgp_8QOVDBb(KX{EgaA+C0gfq1~L!f2tSMBDL*!9VftP%ordVWVT"
    "XP3I~6p_$SAv#QP6LguMTSGVrFmO{iZ8k;g+*Ke7cR+_Uum`7br?d#p1iG`xsyB>e1q}kB++YU^O!XUe>jndF6s!j=Eu#!XopWMm"
    "&`?xmI){kO0=LyGxda#(Ik`fB#WD~sUr9<vt1@SP6?XT>ieu15hdX8{?`RhvgEvZz%@0JA-yJc;3%H^;&hSEfgRrr?NUF{E2C8K@"
    "{R_FXd14WEjAtf#`351gh%58C=mVRW5LCGZd0TNv?z0{sY9{Fb(x}>xs6y!Wxv5n!6LGYO7_bN)Vs`Ewigj1|i(+?sbUH>RwGvI%"
    "!NCczyM?(4mUTeE8tOtJdS1XR+TsC4H@H6^k@b#G`vJ-avs^w#Hq(rcPlKwSfY_1o!3v3`(qv4{pQ>x;z8*SImz^)kec~2Wh(CNa"
    "P93ioKN0Fs^WY*RY-Cu6O8IVgoO3}L=+YY~J5YxOw(%XY37ENG6vD5aEq2zYS}t?gCNLXefe`#{#N&_~1lv=0&pLMH#s2gv^%{dH"
    "FD@{VDG5kjOy*4vct6#eV0?$h0mVE5t8LI=U?DYehNWOh4r#Dzy6<!AqmUPe8KnjFOIy3?Q*x3(v5+{i33%+Br$c|-CS5cYnp6vu"
    "|EHVerzk6TnnXYg49(N3g%0Evy5gGd{sQgXI6e4m4*SCt7VS$nu7dn8UYv-&u-UbPOHJc(42EqhprifSOV{XxLXfpnhaFNc-9AD1"
    "_(##lBjXMuAtFf(@4t$|7qFnL=C2txdIH7wp$Tpv`k0klO<btEPln9_B0doX)oUqwMG0o5seFRc1wyLGB~xnA`EOdME??bNic!>#"
    "Z-euL$e?;2<uqubyDTx9<rgPr4lO^2&Uw`J1$2n7;u&W|LoAI6g&vnsAS)d3IijL-O${Z$AiTGOj<6bE+^QT?rxG>{0mD=@rF2AW"
    "3S9Pb?Y45o>J<*Or}e(3ygcY$pA=kC$rTjVHw5!WdpHjqjRSfI$t_}s%qNb#k0nz~d-8+6G`>PL5qRYcL8+8+ta_o4F1y01W}i}1"
    "@bziFkOSp)m_F>{C`-9!_-_a|IPf{-tgbYY(i1*vgt$V)+IHJ9-;fJ_3e>JilLQlaHj%lQ2S#tv@MS-62)V{r#inq`s5sgj5yADe"
    "J9M>-3|NDcwrwj9chO%4_Hq92{73$u`J4Wi`1d^&qviz2*<KT@=|5hd>l$f8$I^}1Obg15=dZgyfyCSJ&*w?-P<TFmR6I35K%V7E"
    "JEl%lN1s-;z#K2aFNOExSH)ZN3-r6JHh6+N=+34wKa)gQuUS(7^f0kqqPDq_IQ-dO-f7-+>_4_5yV4t!z3Oet4)$jD#`Z4vj?eAy"
    "Pl2z(ABZ<NpABD-KPG=y{>1p&{NeEp@;Szb2{$N#iuwF@^%=KpBfb6ko$HhL*YAUXGlAp5Ck2Pb&93K*y?mj|$Ld6!I6i$ih<qk-"
    "Jo%*J(DM1^qs*ro2b|A39eW&r2O`OHizxOuPUv+i)zszqJXm$c`ndJU%OT8p?4y}e+6T4|Z=d8o)$@q=anH%`OMv^pSA#pQePM8S"
    "_!{9x;d0S6!+o=-*M0Ir%DahcDsL<<FW+MaNv~D%qVt`{_2-+AOVRhE?@C{szC`mz_3b)-+__x8iP#*ZI}PH|>V2OVI9IvubT0Sh"
    "b7gHK$j?B4m>|OgB88P&o;yPcq6!BX#2OAeh(H{SI52UP;)o@~7l$%LH4boybuuN`>oXW4E+Rxyute0P@QFBTAz@UPL)vvS<|6#c"
    "NQ|J&@tM9>M{NXfj^zmJ9N`h{Iqq`|=z!3{VMdCM8hv9DOA=N(!X((txRVgH*kO1$KwURUXEVP^qYr$OBwa{VIOrw*bttT;*a0%J"
    "vcqN~Xb028)fr<u;CA%wNIb)Ghv-D>4%~_19nL$lcaZP;&vFXDt6X&d0|O18fyL=VW)dV7nO~4<IP37Lo&V|mlcA8TIBy|^$#llK"
    "jT0RwJ(&SH8zM1sj?}CmYGuCrnNQ)N1_w$FK&Cn$Ct{J2v1%&hfKw+aGbd9yXLU~S^r=2qO<9m*<f83;Z)S^`IXaDWPU-wIlT9a{"
    "<e*MR(|5_fT?kI23ml&a+3d!<xH-`!;~kb}neH`#cz2$Oa^?l3&(5TkR6D;W)ppiR0`6R#v^-OE=j%@1dy03F)jPu{*>~O#1Yk74"
    "zyKJ5&;nosoj(8xLKJ`&`Z3P#c9z?pFa!m1`-p&37_tz0VITuc!|(=3hd~eUkHkU@j2I;`Vv_KQp%hRR11u)YuDrf?f-#y4d`5>C"
    "h|O5Zgf&K4(+dNtsB6@4jSMU7Pi*L*oI|&gz$4>GKuSiJ0GbkXG6H2d%FtBeRK~1;uac=uDb#m37H705wS>WRc25To#ZXyy$;f`q"
    "lSXGZ8P=O%n{hWoaPSoY=D_HlyF<jyCsX7T+cVH-)XxZD!hwbcK?(i-xYQCx6r$*FdS9cBf*prNWuF>n4xp^+L<gJEOMpx;P2kN$"
    "I(1wc{{#v(DhfbqtQ6QZAynh323HNVChBSg7BJS)jU8Z()(W`gs@N`w8Qlfu)vK~A$#!XO+wrqML1OUY>l{ok(SWkBWy8!M&IX^s"
    "p$$ocPA5`r*xDGj@$3Y*4RnKfe|DLyCnzp_{LF;R!Or!!hr3v3HUN4*Hw(zk{>0*a^1;ohKXChv{dai+`^NZz`;Gil1jvGbs{<|-"
    "xNML$1lJQNEx5`+!69o8DnlgGvARSd$cdswhw@;R4obGR9Y)B)E|02yPza$WlI4*_VvPp5>L)Ix*zVd^mgjudU0j55MaI>cEY-Md"
    "Lj}jh9O^nQ@u=8C)n}oi+FcOpHe0w^D?<Fu6=xNbKC?#jp>eUIUA<*Ku(C2mk!t)XUFBm2v~_XIl`faPTms8_m}_H{$x^L$(!7OY"
    "O7AYM@fJ^304Tqy4ridMxQ@TGV)xut)bU)>qmk194mCf@e^dfp6r?`rQXy5ttRT9a=-Q&|jIKGl{75CzMM)=Dlqz*wQ@!LJQsm!H"
    "<q(*Ou&?<3sI*u39IlU2Ds|OVt8gvVWmPJy6kA<)r3CA0EQQ%D(z;^n@~um`F6+9&%kFaBmlCk6!Kw={3qWK8K&Pmc=Jalq+`6}&"
    "1B0Bp0!=a6b!nYXEdwy&PSmg|XS=dJT%hkaOW#=rcTL;{au>^8ICl-5a=I()6xm&GSLK}uQegx|dDPPR;&g(Mz##5%!4wN=P5mtQ"
    "C#a`f)~-fS1CATbc2DjAGy*dUAQvRjz^nsP5KKofHNh+e2n*&en8pC3VPkJv&35QkS?DH0Gz5nrOzFepsZ|g(vnU``%qKr185bsB"
    "oc!fab_PTZb2gxFB$dOw4wF1g_%QjyJP;@$si%(v#GToG?QYR)T8WNeHznSk)D!9%Q0eb^a#T!LF%Gh=kkFsh7FaG2Ud(-g2IJri"
    "a!e9s%$hNUrvF5(@gE`FBwq?~Bdf4=Q*^}D=_A=Y(0D5EyFFX8@$|W*w$@4jW*Y5D5xVn995ROpI+2-0kc`YXf_juRBy*BXP%>G`"
    "#3gf>pfj1-1j&iJRZ$@XD197IqQs4AW;pevO+i%L=-|*1=@<&C>YY#i6;v$FH50VpYMHhLgUe(tcwNcyGU3bYFEhc+3Nt~BE6B7l"
    ";x)Kr8ku-q6Z;(dRM_X}0&1i~8V3?-ubKjetBhSU_kA*^pe!w`BqL`+*OaXvi8Q$~OrJBC&cr&C>`b^b_YN9ff?N9Lq3MzS{^(<z"
    "CKVX#noqhPk`PeL52UWoQ!U-_v>VNGq8l4pAq+#44dES{f(RQinTe(;nzLyBqPdKwHNtQ-*%96&vGO9on`szeOWCI&kU~0irfJ)U"
    "@}@e7g_f0KCJ1|WGBcYwkQV2fPZsB}gOSC<_9xxj{7;iXO$;?j)O=B>qh^uvV4#+YV`{w=9hdAEEXP+eQww8gvCxHPIvH^UCb@N3"
    "OlKtf)kIi0v8Knulr?D<{%mq-O{_J`){I-TZ%xF7lbbwhebyE;A|sft!<$8Z(`y~1j{d1iC5SG{ZGy0v!sZP7_=ZUgsW|z?)YRN_"
    "K*tGOWN67rQ8r)M<Yg0?O=>p38LG2c&*XV-uD0rmS<)8gKTiU+%*()qRB1yzM#(h|K|G&6pPX#dvxN(rv<-jTRBl+^CV0d3PTsdk"
    ";AVuI9d4$$N#pRxv&mH<AN=x(w&KkTA$6&rLMs=V`Ysd&n>A-`6y%U<K8fyrS3t}#;kkRwkB2I6);t9I&!^fD%M{Jtl>4OL!^Cec"
    "Z_Hz+K3hqtYESb=)B3UC?y2g_qvWAl_@=o#Ky3nU7;x`^+XxP=eS2n~fm;sfK5!!fJqe$CRq(w#7u>~=9Sz3jk>jA{LGRDXa)_I5"
    "H%KIVY`b?N{uP)+h2pTgEZlBEUynugXvXlJdypLQMLC~69JF(oh(VLb=Lw+5->o2S3&|D{ThF1a-p!*pZY$AAMWYFM!5!IyQY|Rw"
    "uTBfyNSROfuP8^lb|yKWZ7#sLG{4XX<CYk@W85f1&rJ5uxS7VCHSV&>j+?zd&D?3p(M7qe3VqzSgQoOJ32%CPjxAwmtr*z_<aQwC"
    "HrFMFS)N@(6biZFXe)Au5zR*KJE8?C+mYOx<VGboEoB4K_Dw?TAhuZWU$XnDTd*`6qkN9KWs3Txumv|Gs6<|`+pOrfqVp=7u!PCG"
    "HLDqQhH>7I6D1x*aNFHoZuN5CmwUjnA8fgoZ9W^uw8iKl8#sm4)EQjaaHj1nvIgY{Ewf;;dEBa|(}LzT!ldkILw$-qH(K7@{YE34"
    "d*W!1%T_t}&AExr4RzUE2TV)LoxAUJh0}F~Wx>f_J<~?(rHgO7DchZhCv`^X`%?qpapz*c&-Oq%1+QDHP=bX3qhQAkhNkhl@6b(%"
    "?nrcZVs<L}<hWeaw1J^Flx>bJ3+3*B6sMbB1AChwYmnvZY@%GWc8+YY%w9_Z3OX<;DY`F{7EO0+lD0mhYC1aI-sx7)Z2KHOiu+S("
    "26ZDiH&3yhdefgy7yPju2kN`<#sEHAivB4Rq(}84Eo-TT`fO(926c-o-L7tY-F6jsg`MVDcgnhJHalpEtLdwCi!BLCH6t+{T(Akq"
    "7G1bi$C}0Tb#f|{;^tm;`BIN`R>xbU8TeR35}p9?e4$lA8-{k`Y%O-5v73(FfSk?9#w{JUKxWdlfBRD|t><OgtSq^$$qi7<#w_+J"
    "ahJ5(rFY8)>b$P$sy>#2X(!vR>A-d~HhtOIqwR)mcW=9sJG;7R@HS`BCr!;xaEr}llQ_TXx_MkL<EHvEDm{`(^Wiy<8_;RrbUzjC"
    ">7YzBt-F7nR(5x_)8L-X?(Ted8@yZMvpwD<fQ`(BskFr{^_J=znR?(zzN}O0o_rLu-AxR8?6`s7R+VTpI$Tx2M9V+j{}uv36TtES"
    "C<UZyfF%U1Ctz)X)EQ`&9x=1=T9RPcjW-(!D?PO^K9Mt!5XnfDao1wh-T-?O@8sd@GV^wt9$l`LjDi&v5Ld9y0+I_UzhEr}3o}@x"
    "Aq5-i6XAS%9L#ErhXC%W|KMh&jV^?+u9iCS%`)4mBq6NXcaY8c%2Rm)5eoDuEKR}HY{3e&E1qx~q83)Tu-Zi`U$|pz;X!yUkulOe"
    "+v*uvjYe04lib>sv~mJROYySXd*fQ7Ls_h~_;4m&mhLS*^*xaKu<8c_ASni7Wf04RSTf`(AF_6eiddBeTq||Bk}u|7?By=^ZgVfn"
    "U0~MA?z-Kcu2oKi4cJDo)u$LrQflcETQru^ug&RZJr#?qSZT$oD^_5!7z?^AD73(d1H;24+|1pF6M7re*tG&VJyTv3-u1MdLnuay"
    "F&50>;6hIZX&I}`AUI>~ne8`Zg-!HnELLOTnx}}(o{1#0XXi<hf8%SMR>ZLgE;=~^^+vjGn1C&Wz4?~&Eu}hxUmW?evz7ZP)PrV^"
    "<$F-_NmU<9{8;bD+CNVnpk7iPh@VZ!3H-$tI__&b))*RA93rqmDJcuZ7AI1{7`Y-n1;03Y39M?Q`?h5jr>#^#LJTQ|k*tzr$t24s"
    "rIgYSfhGPlN49n#V)BdL^0K3WO}&lkZ);m;gV2u_$7&5IAoLW5!UhDnD3qftB88q*YD-yY%BoXVph`6=%UCNPL9L30Vx+)SDxUKv"
    "k!s8IqgR^#H_qpk#BAH!Su~3q+li<SD{E_sFJZ+k#J8-&g(O$Xb6Km)!d({eN<l9-%IZEjR-t)T6k4$;*i+e?!kdk@Zkh#I45FmU"
    "7$hcc!n3SIM!cHxWT!qw%g`^gl-V+EbN!Gzv-X*F&{7l45S-3w7)9vnLFd;w4o+d2HQjo{j$|i&mGJYSXLA~FwQifXGGK!+e2cqP"
    "Yy5+ADt@pK9GY;c5BGe63W2O5mx^-RW)%`1CXtcWkbN?SRq3Q2KYiiZ%n{hia#&9}!r@j}tKQKU?zH$k<M53&lI^z7Nf|v9^-^8W"
    "QhV0jvj$)4@vZ$-=}W*a75uDjj|98(tDg6Woz&`Q|KA=~2$WP{e~Je}lF|`jVL>zoosd%Rw+JD6gsDwvp+c(`TEQ^Y3@zoVAOp2S"
    "oK>uRR;-99Nj&Q$x=Q$PhoT9RHqtS5iS`ip1zCepM~P(_QE0SSBf5>2a74{9l^refXw66KKc*HW^a~Us(TY?&j(Vit8*DZm@M*2O"
    "ZQD4W>oXH=S)EeXqp2<`uvw1(Q-Ve`AxmANdT9a7m7<+b;`K_!Osi+6lIF}l++w9ou{2uJ=^oi7jyPwxN_n+U$#rGZ+O?348b<Xg"
    "`bqMpquPR?XoFfN6va@Bhb}AZj#M{LH6FE5E03lM=`^`n<<^>VrB0>r%mf^DkYKg>YLgk3=ZGv-QQK1|RTKb}QxBD)wo_Nt5~~(="
    "7`AyLQb>6ZA_&{2q1u`XuGCS{bw%NomeVvjPd}692*KWC)pkYP!VdAf6=k{XxQ>Arx8-LOWtdo?T8c{4Rzz#juT3pm3)@=d){3{O"
    "erx{|-BZi*O;4@qd4JfyEMLB`2R}VS?|5qAq-Te5kh(3{3*#W^;!46%_9a2F-Y?R>DFd9bDgwb43r^u+PAiJjF1g&6W-#<y|Kye9"
    "TWz3Hyq`_{w2D>B8B?8*z%fe4=tmVd(af5X$fzS*C>hP<)K9jUvXzysvYd*`h%dtvUJgQ=HJUN<nLqgo`9kYbccv~jo`Ot0)g@4<"
    "Kg$BqRIzM8g+M)pP(-DzFAZrTWv8t{Z9!^_Q>RdMw<)g(jy)Bv4Is<&sQs{D+Ig2f*OuDqshNF`RkZc5b6yAyy%uFXE9JN0d0CVj"
    "eeTriws5yqyshY+>fRQ;(#3`PcgINfS{U4a%aO{;YfMVwENwg`!HyNj0kk?YE5oYf$dfzYB)CMre5BgCmDksLs-0W<+%o7XiEc?7"
    "l>v}US7711Q!*h?z|++$Z?LDobo#L;BwhRkkrTT|Zd%bDU@rN`I_fR{jt+ck!doETYVlT%PZfCs8W{2z<7k;r$}Y4zyt6vJ?=C6U"
    "Yi0Vm=+T+RVu5?~=s4e{wODS-;XhRt#NUTzf^>e$=v!0Y0{a%*PvL#=I&epX`E8|M(g^!Ftg~&^e^%B~&F`iVHdnh^WY89m1v~m~"
    "?qja$D`1NO+y>Hlz%~T-B(Oh0dKK8LPRwJ7rz(D=UHY|u-NF1oH9&=GPy70rMmxOtnU30>KE!K(g=3djpUf+b80^V_J%gPZ?Al-p"
    "2irNMwL|*Z^t68HPcsN=f8eF*^5=W>b6qoKB)3ZeP9w$Csl#>@C+pTT%_{J%u!RL~7B;r9$%P#+?0%6>7_O_T`h-(P$1K6v_pern"
    "T%hN3T`d(j%~A2&*O7*4huk|%q9R;CSPYvFJAPpPVIPnLcQFXDSx6d(5UQ)njjae)d;96oxPP*X%w<h43y|pAU#~B_ndmUX-$Xp#"
    "eV^VZW&x4j*c=6)6kDd)KE+-t_Ekxb73x+{daYhx?8%}#({N@wYWlv^s_2v?NwwVoY=vP57>bBW`K^J3TJ6dPmX<y;SjyO4#!fS~"
    "ov{T?+R@-lqhl~xo89&`m1>Pc$oc8T{$o|+C!O4pQbIx^X{nO#GaE<8kIi-P*|Fsg?mIT(u_=!odhFI?=N_B*h%z;N_DwteT*uwr"
    "`txLJGC>%*C@$Jm7d}sQ;j|YLUD%m1{Y|(K!A7(<5jI73EV6r%t&D7IWQ!xyMHOWXtL|pPtn>FLqu9aC_*@ezpYy+x%+)STilQk$"
    ";m~BWCVZQ0;e?x$jh$@rWXC7FKiLV&rcf%?0xDt+G_691qnmA|ep(YywjJGn=va@GCd5@Ye&n*E5#owy*(y-8(-o#y_P??hmW{D&"
    "l4ZjzduNGx0VWK5q+NWh$lvY0rJ{=bNS<pVPyI>!d)vwjM$4G#@^!KJ<-_F51Z2V)%qC$r46}Qfoy6=aW`nVVgh{da7>TahRqIa{"
    "%wAH@CD}i9@zthlnQHcw>_-}*U98C9cQhnBfuD5d+egiwYBpH2*_ye5_FzNsC;N__nTuF^f3m0M^7~v-wNKGVefgOZL!iG3$e*Th"
    "wvU6%V^cZ&<!m))+c|sC*^kcNbhfFZ*Eos(_OcVa1a&U0yMI{`dW1GH#~CuMUEs<LWGhx$g&B@T`_mb_EcookXJ<a!^x3k{_I)P#"
    "$kQ)H2y+Hr;}2VNRy00Wl<o@KijhXkn*9ZJzu-7{VQN|ONJKV}Ut9`rDp1S3&`ySSHMGN_%?@RIi2or4SK5xcjn<!*@7#2sE1Gtr"
    "m>4a(XpS$&wHG72k%MF>4;m5$`yL}ldpg?R(Pob}ezXas{UCJ*(b1-d2LhmC2ULJ(5XFjGt|-kr8eWu+TXX`W0iw7J2|j(wSXt7K"
    "V1rA%E^T{h3rzcA+8fh8nYPSSozYE+C>VoWIe{3g=zcEfQxe%OodgCa^_tzL(G7RQV+V)9_R|ian1R|C)E=QW47GWvjYQ2sqf70i"
    "-zdad#fHZbFwvY|)8~SGDgX(68pBNcoFY?=ZF+s0q0*&ii&WfFZJcToRXeKMUDZyjHeKD2BxYLEbCGq7TD7Tq#w9-%^uI1TBWrCE"
    "+L*3k@AQg=XJktR%w+8=YmZqQ&f0v|Mzr>%-LxO3UoA1?vX8C8-Tzt7e;kKKnju-_?b<h297kK};;L(dUA%T}yK4(x`|;YF*FL?r"
    ">=o+OKfR)g{e4~HAa2{guEz=B)10ZKZB%)t2v2`uI}Kwx>?$%=#C9dNL$U3OZCz{|V>=p)7uRRH9aHT>d-pTE-CX&f>mh3Ww6R*Y"
    "R<<P>xAnCB@~2kvPJ3pYnr+%_182KA+u7MJ&o+EUUC~u*2d&d+E~VpKPWxQWPkvwH;d0Y*a?{*-V{dA^RAX3e?`oPd>}YLwYg=90"
    "_SzQME{&;V0~p5p9ZoQdqwM+&K4h_7)6<~YetWteQt7W-w&@09!fPE1Z`{01vB%@vcHg%Cwhy>H!R-%jt8hWgwwl@Y>YB!C>;4fl"
    "{#Z^L+cn1^GbK{D8_jKIZa*NCbX^a48lc+?-M;8HNw;CT&C~6pPG2N3hGcCC0v<NP$>sE)m-CbT-%k6#YG3#Ebb4Pd1Kjk1w<SF8"
    "@HUFKX}lfe?Iv$$d7I2Hx_`S**<-PMQX&k+=C7;yUynq-iRF$7<Y%z2FK+c#@rC9Y802SDm)i<==2jb4>lVuvrs+=GMZI_#mxj@_"
    "oC?j~tfv0rBe^nMTqVnoE>N$hLBc}ez~bCRj8~$neRx%LjdnVp1_oxsW_HIho`~tk5f^E}_z@lcvYH=Oo38vgo~EUgiUQsbZh@qB"
    "1pQmT)UDJTbD}-iH$bn0#Fx-$0YqA-kMCq;(e-zW`N@p*KxoiG4gpCd9Wxch_H!W`r$H`ldAOKNyhTflBtyBV+fix2sc_sB)Y@AL"
    "#SE7}`ZJOr|GSp?i-BxO%OUI;ruoW--$3%|TOR^!&a?@Wq#)+z^6b_%EcYpsq54vDqm25<ojsExI~dd-pKD1k+vb>OTClf2&4q~k"
    "II>s@4y{Nn>xmrKVYZZAVkvZ*`QW49)5rjXvEd76XUbfkvHRyzN?KWU8~t{oFGVMg)VtdiRXMq?w<=FcJ2olJ4>!mQIG$VEM?GF3"
    ")Wi#Pv1+qhTe<V0Vx0KLmHhB!E{;qAOJw_uktRqVE75zOC}SzKI<7!(Rn6w+rfA1eHzY6Wt?HOq30bU6jw!PL2>Ws+zgkuwN2JUk"
    "LO(a6CiS}(QtCe10eVH}p1lR=DOOLNe$%B6O_n^flSlWRsr=5YSV{lyO47~y*j~J6v<{QZu}eaEQXXkk<i?2oaI6^4hcn||f_zQo"
    "mUh+d5^7H$_|`cpdX|ODZ&y-2jn2ER;L}>|K@$XiUBfzL3csl~>+m~9q_?1{d8FzfSre#h*tg%bsxn8B=0%)7awYRWEBVy}UibKR"
    "tXj>@Aa{H^he5+9kr(eT5*9}TDkB}6`aweNM@I@QFx4N-sIRtk?)G=Tzgx()Mcr_aN569l7!x^)YEoQRMs?THCvshNBO9R3p`6v)"
    "HJJ~b8-CZwN=!9nw);o_?>gqE5w7VGO65z<{ArVNtj9h#yI@;4;3$oF*9EszJ{`#snIk&B*Gxfyi6&Os5YvBle_n^?d6efmTs2h~"
    "#ew*^F4{h<G&Y~epu+KHxJen)aU<sL(1+cKT1+^hbdC%bpVF|Zwe|CO_QxUaZ<kRW&28rbI-i~tS#CUfcUqcX91#;7oPk9gJ*8IN"
    "_KA5Q)oE%}md&3)N6Pp|E~EXtjDe?TbJ)b;<rDyg^rUicW8G9B00VR#?Q4BEES%`BXq75L$3M|xPbfB6y7XaNc9yaKund}6C=|>@"
    "NU7>>GjT0&)bMTKB!dxaW)oe*v5ZSCA~{_67Yze*Ao!B7yH4%<-&b*nA!m6!N%nkesy=U*g4l%gs|vW=C~8HzEcVsWRTTN$v4Y!E"
    ">KFGtY|S^PwbJ=Nts*_!H<51q<zwBp%%a7S;UzWhL|@`k!#Qq?6a+YrT0dF^BI%R-4J(bARRi?By^8j`RrJqQEXR!E0r62hngb=t"
    "CECeaRYh21BEN1Pzn}x18r=L`KW2ngXda5tDx?z=;&7b#C7A!Q3PRaxP9Gi%Fc7j-v?U5?1!g^SWRTP%x`9$6q!#J%sA)K!6^qFB"
    "V2b;QSiza0CfzdM`r9I4Jvg&a8z}0cqF8V#04x+&nCWmi=0+$NJ=BW%iX?ah3wN24NJUB(=gpA8&x<HOui-czbI@kb_2WIIHoH{W"
    "P*_n?WMjq}AYv}XuCWF`C0006?AWrMBEWp0CH;jpbjO6(Sp?c;6k(51OL`nzA%s;rx2IV#xOJWja}SCFc&3@lDy)$<icgjmxsq{u"
    "{dElki|~vF_rr~cCEe7usN%-WnY|8OD9J_+BtA;jw$44&^f<22SSpT^Q_cO@V~pmm->jiM*N}1Ge5|KC)k(hjbRA%^%|S60;*Jy}"
    "6IODIHw!0s{}lh~_)#Dm|F9$DXD0XCB^ZB~4uv}sA84tGyfR(5!`Yx)h!)RNLzcQFuiw+=4(pg5@XjtOGQ^X%1oINwZ<gTFJTa)v"
    "_iU%(KJZBkPXR8WrF-e9?APg~IO!L@SFwW#s!@f%sCTz$KX@1z(F(?IR?r_AXC24m!{h*WUs4gKAg4ET>?A2>)v!XcM8mI;==fgl"
    "lk9fwl5w0FZ$mALUjMNGx*Q+&<#i!YK^`GDLS(35b$35F-dOr1Z;BT~_tbGhk|`2MO@|zJF8q0Z$5r4z&PQ%0^)P{F_N*McU_wT;"
    "rnL@+xShx^+@z_k1I?rZl|gSdF!s;sT~t7FbfvwkejP=1Asq0Gy7Hmjip4ur{JS<==(Y!zP~FVKth(`lU_iC{zfA84OHuZ6UPz%z"
    "fHt}oN)~9=L}qSR`({kEhz1sszDiUFrY1;>L>7;&Rru5N<#T!+ln-Jmf?8Kr(5rXD`2z);3mj&;aTocv*gRUB^XjcPvr&4%G~`+s"
    "hTBw`;C)Wt|1|w}5ILOfJgaSL65=%Fdvx9`)m?N61*gzVfPq!%)+3E84h)(;PW+^dv-Ph`-yb9W%)#N+i=mBl(EZ?x(o5aNuDh7H"
    "-Nnh_vq}B@cFXN)|4h38)33izPXUoTL+6J(JkoFhEu3ZDnD{%3qgd)(diN;5U3%oY8uZZw=(xYw7xCxm>+h#Gflv|rajNP5;^TIi"
    "1K)uO8r{3ro)$A{UP*|F&`-z8DQ+o8E3F$K2ghrFp1yxhZ!-6ygy9;w^ddeK4Z77`U9gWun~n4p^xZ4NiL1%V(~7pi8t6Tw|H;7J"
    "Kc_E_*kM3Es%wp?h^xjU%oO2O)XJRdE`_jh+A89^6FQ@coKT6xR--659pvba`pfj@FjO<e@z0^;f?AKh#G3fJnk?0_Yb#R-$mj*!"
    "0oPNip8x`#4#Y<C@ulevig#1|YE3i>lnv7t=#SKrmc2$%iJ8|@DwcZCOL1Sa5IVaI8XIKx_M6%3FSDDuL8GoxKQ;HOQB&wS{9}P6"
    "i!5dpj@)Ze@bvCgNrP^R?potaG_d@6_V%3J+^M<TWu=-Xzex~V^@S$V-9pK+!irj@An!qSsi_KRH40=~-Rx#b(Z9|Pf{UFDTg7ZB"
    "slVeXsg7vQzIdOpe=Wqh)YKLK#c$^^H-$ahPobN<JPi8XXD(F!Hn*7|=?U`yea2?U%1Am;kiZkUcd9MATGzx>$t3}FK&tImH;nTA"
    "W9ser-)`?WRbcvZPn<3dn6(>1da+)s=#}(1oy*0b%9(wjiMA*les${Z^yk<LPeC$b2)be*4>w((3u$3V5fO<anSBgF=q9ro%XV2("
    "eT(<2Q<KOWoRIDm_1uGaXHDJLWp?-!%OIu}YIkx%xyTWftYps(19#_lQ<t3Dv0dYH9MgaV0U4()*fE<|o80Z{Qw6S7EP1)MZDO)N"
    "rSX|kr1-|v?&a|Jo1!`kdck;pzso%@bEnA}f;8@r>k7Ary<8Ada-4d8N$h?*bLC5r1AH2@QG#1Y5+FdpGe()Jsw}R)e?>aSrj-kN"
    "CB>WzKU+bC4yHfOTr-$^&RksE6nz3@z<zgD8Wg|IDyU)xi2ARW>Bh>5U_+LX$OsR?@%|-)`t8gnw(FTKm$1N#sX{e>tg?Nz?82OA"
    "9f*k|o|2^_BDi%sxGi=CFMM_8>YBq&N;{{sN*J|SU9mnT#?%}y=}$4<q{_UK;<>B{<Pxc>c=I1Kw~X8g_YG)3I)(g*Osj=Ebbvhl"
    "RJ6gQyAp|l`Dv0tJ(daO^XMkctiMkTXQcYCyJ<mv9K!{nYL$;A5fQTTm{>X;NJqw@!`Y=?vSky-4O?76{`kto#}jvID?n-}qJr?-"
    "44B934u2s=F)@78d#xtl9%&iaABHf#J~5#Xr4&#!y5Ye}(Vd~K{rVW`*avS?m&>wn>P?-g$H~e=|Kr5v=Xr?(D4Zy`qrVTbi0!{b"
    "S(?|)O}YwW-i_?Ozh4!9IBTl8n7!t_KS$)hnRk0$mq~1V0O<%_m6qy%^W?XtR`x;z+}_FRQ>o`#M{b|bdFNl}1yAMczXn8FwMLSt"
    "1Qy(BSd$wmow`3`Ud684PnTD2O8Dj==;q9Pb>8!s=@LnuXhPyJha_ul%-i{_us4`CjuwDtqu0(c(C*jfT~5HvlB+eVLXdClWdTok"
    "I}|Br^Eqonn+)2qL(HP#&K8>b_j&72^R9=jk*XyY2GW42X-c_$Zu7qiW%Y}K0<;Hoh0%&p;AY#bFVAas-n2aL!!p$<2QNzqR+wWj"
    "_tg$r3*V6i>5xBlGj-$e$$7^Y=H*vC3@NEPXaV&H7@PW(g?L#FOi1TK;USXmv6FOb7*tEjo}2Q8dEEr21pBxr$1G1mC|W2xwRtP6"
    "9fS<9INRx)K8u@0*y_v0kAKeFKId(qD)$=d9>g&9No<}od$0!6>VMp5+#sKAGQ#nR_l;>0KLSlbBXe0<0O`FZ=E7v>D#n*kZ>2|}"
    "*t-lv@+5XG!y@<VlNK-(93&|Zs4(b^Ry@jSITh4_8&SnYSYMd$w7JTB*zokPla|lG)(x<xp}QO+{xBd#QwP~}JUbRY6bJ4FUeWY!"
    "$u8ArWN{bIS-&tR8M0Z&mmp8L7k!2FY%iPbz)iMNhhu0#VkTxUAFlfM{+l2Fan1vxu6P~Nl)B(d-`HqIlG!L#i#e4(E{LAEU082O"
    "KbTuc`PUcbJf8Cy5v0l?22VYy=P{FyGyOa1wtzFzD4Du*qq~y)ojEtCJ(|Lx`3Y+^0SnXAfid`<%GP9qz%CFfVRXpt2V&5CVNUo%"
    "%EQsRGSN*rI8}wF0@Jka+8F#!g)c&+xMxshs&2fR;~R6D?gm$RxmTnEU@->mi_3<t{LcSh+L<N6ksC?$F8y6J!@kT_#`+{<bN7Ki"
    "M^YLSo2&$WBuYj`R8=kjBEp}uM{Xw8=}l?6HM|t=#qONppHjvrWu+93jUrv0WH6?KTGA(r5T%3)Z%Agq8oarsZCv8_DGSw|9$isa"
    "S=`TGfU)A<aN_A?>)LGmitW_cgT@{~|1M>7%IMK)bm$s^rFJA>Fg$go<Rzr-!rF(UtkptS>`GfdR;zxW(&MIDQ6MW6Z7^v)!D;dR"
    "6Zw_`6^PZ(x~)NZFFSj2>WY@WOo_m+8cU(8HoO^-T;65c68$YFW4re5p{~4744#?%CS`gK(}SWq9?M!aX?%f&FVlkE!1~EJM>UIX"
    "3LEKptnqQ*==UkZ&%;%;SWY|qvP;W-^C2~_<@tud(%EgvMz;+%el<qnV_g2%8Ka9s(<OA3A^OH~2#LZ)%H9+0@+iG?n?nX4ON!-T"
    "FEUnFAOZ2K#N$bCIf2=$K6^I=O0>EqF0zd~k=cu`rt81YSX^~<<D!3TS|Mpy*@HVa?;Y-<xk{{oTQi9~d#@J67a5BS1D=dw4k;st"
    "YaYTE_T4uJMz%1`YRy{<C;2@iD<8|>-)79aqAxodTMMW|Pq$PI5Y+_q+eY*^KQL)3+qRE}$oCm1l_ogCyLH%Y_8?(>^WE4vD$H)@"
    "3v+>GKeo?VHVk`_5O%t&&QdXXq@}|fu|}QZL!x_IJ#*cKON(2jXa}tq2|<#&(5xA{=5a1<hpG+8nhFwd9Caj}8%<uq=GEE={y)lg"
    "|B%r1pVACU(`mmMwWax=YX3H^8Y>|`spayjQWnPIqD2QWeUXrpg4qX%wTJ0g&87^Pn(!qu%($d_eMBt%1IHJWw{f?7nQ$<Z<NCi&"
    "uw^$_*VApvyB4LDkh?TIF54e_Q3$_Qo`ms>geEA!J;<(VT22X94dGs-%eoRGF5Kqyk{*sdljl*z7YVxywqc7O4I^$ik67<4DQ5$x"
    "B4l;-kcoQ{+Dhj9GNC8pIqk5SVTU#WjhIoA$(LC>Jsqzp1xm3Z`K5p53;&oe{J(tJMOsbOwcs70@+ET=TyNF(pzJo5s<Lh4q_X=p"
    "U*>aRQfA!ARYQAINh4nD&z3dC*_bnxs(|x`R1U1cf)+Vn{vu!cnXi59iK#<`N5p0KQa6lHm6vSa_AxiU2O#eB7~rdP76`KcW(dc_"
    "l(?~TyJ!tr=^BFqd&@uENzrkacF4PIg$k(30&tK}`Ic>|NCPfGF)2p-Xzl{Fq)1xhMK%vjW|uw1>+*1oh^!^rJ5-}S%{FBvyRs)h"
    "6(`(ul+8L4&h_P)9xuF5qZ?gP<0;z~!6bwJriTaKWTR31v8kIJa_j?&$w#;UgWjBl0S}vr>6Ag~U&CZ=w^d$b3m&Kx=!=(%8Ym@{"
    "ZAGrvW(BP0g+aG$HqHKZHX3AZE=byB%nHI+TPdpW+Az$Drn$#TW7{Kv*h_z#tvK6oM*&Njyp1mN>^4o7;~U-s(Li>Z#dNVoIm*^Q"
    "n^-I)A`7{;BP`%a!!Hf)mrnU}8w;?V81D0r|ESdbb2j{)Kijj_ltC>yTF?wo(K1gDVQmSgpAR*XCN%+wy6>~uBgKFl*kyTm09E^>"
    "299!NGp;~zbQGlXMYi}eTXlOv&vcvHiX?B=3HE+TW6ctPbJheihh;kZ#~0avJG&<V^@?$3(e{RaNZo)9hPw8F)dy{prKEX%lZ?`s"
    "lp|idKE<{vVg`5rj)tUZL{qm8=Q73%A`^&+!vCBs{41AhauJ$v*>+Rer<A0pyfFc=c4K~nhG-#1_e^X1Iv0z~$DUBbLq8FA*)yar"
    "Ry`s<ZNz*|=|*66&#u1972Vv>J2)9-CJBWnvMK0eT^BJ&;=o{GM-K<NTnCG647fQ0B==+o7jkK<o3l@~jEfZ)PUf3j-MO-P!G@qo"
    "ypVlvOd9EF7&B-ql(vO4%{y(0-sVzMWcON2Fsg^m#`x*6%0N=g+tvv!n-S`9{Hi_jyIjKsFRXqZ<C<KzpR06StZHjdLd6J)DJa1D"
    "Dp%UM$_9(=&3$>yvUTamrIk7}_#GihL%l3)vA@q{(2p-VcE@|>-TaW1O9M}7V%`x<H8b(mGh#bec#&!=(7mD2&zAiLiPB)U9MD2d"
    "zf_RfMHhWY6~9l_T<t;S$uPG@n(U^@{PaqtW>p&Y*p=|7cu*4L&C67NFFpHe4fE{lHY_F3)Nb;kl9<Oc9Qai#9$?pZ^rkQ)7Z`K3"
    "cp;FgBWl|YHfc97-9IibQ~Ad-`jVmkoGl8&Q8&Z1OQ6Sb7hxk;+xt|O(oq!Pm8ALAoTgI+QmMh0@E?jm5w%mS^(2*Le#L`F(F6~x"
    "KbVrh9XKX8z99HMgK_0$Dhu<t#m##P>;j!CkP6#};x9V46sYERsftteeIkd*|I?p-y`=o5uu23V5aImo$;{W8tnyQdA|sI0PSm)%"
    "DA8cUpD`N88xbS!DNKAMzsnS#Om!c^wJnu@LEb(XaF{SnigZqKOa5&0&aX3tf6KH9jm#)bpagzX6n`hI4$@X76`QcB+LnLO6!=}H"
    "NC87|O1NSo?;GU+`f(+Kc(~bhnrdO1(R{eKiJl{HG59Fc&yU!WwygbyRxRVewv?{)_laCW;Pi_Lyte1Q%M#xxqp`(E82=me3Z=bE"
    "l${6xfC<Bz#LqTbG-Q>RV6;SuQ4K^?#mBXmi2(dg&oXIwNYm)}=x>CL;oN?9ZMT}s>qG``fIm&P#z^x4z$;IIJF@+JnXt~D@jS~T"
    "$zQkcUYeYc0Za;f3TZjmVRzdUlys7((;tS{p!P@_(`qt*AF9P3ospsrbr;3JcX@^n?9p<1^+60Bu@6T>m!dZhFAoM&%W0nKlV62o"
    "ty?^MC*kjdrJp_QgDqD)6Z$?+@tF^m1D&<FHFwHWF*|zHU%|S*Y%yK>Hc$GQr<!IZ1T!|%Y*)yGxn{N8FFe9C)M{_ibf1)=y<kTC"
    "!DEbjm^4~SqqucHCUP3{x8G-RE18Xe8iC2JqtN|jurO3H*?KWlE2mk4r=oPqOpqhB?b5oSA;V}k+3XwinA<@X4ErR+#*Rr(ss)d%"
    "J}p}43wN?x4VRIQzRBW|c+sD+W)TFUaZU@~Apon17Bg2G{w{_dWvLdb>yqqETd3@Kn%x??`ivEXvn-qxb-)kiMI~3-L-BWkCdc3$"
    "=1tW@s%KfEr=~=wN!6^%!k!dB02|03LN1}x%gI^7n=Hfntgy%b)7Dv9h1{WwGRcZTtL+*%Xurs^&!C%U-(XNDZ?8BtFdS?9ok@q#"
    "M3%3!gq@`Otf8e!4Z&pPL`dMgJMt1{J_aO9t2|#PY2Nxz?q|K$d{uNatR#T@pc@a{J-$s6e<mrOuhN`Ga!Wr%PN@`uLiYkbHc)83"
    "PqMfBfT6(``kGKpSTC=DoLjq*wq=BAc$VPnB&Hl{|J|9_P!c~XLFJJ=Fa@VCX3*kzlEl|Zn1eOAY9r=@rW;ohTqt2iW1IlZufI=X"
    "HY<W|jfN)oc?5-9IhqZ&Pzpv5P@LxIR%|zXR%x_|^tN)?HNkUm+tWC;_c^k+z>JRTf%maP-$00b8nUoB!Fn38ag<}ziq#cN$!nns"
    "!Fj?1pd*RTYceFTzRi)m@nsYpo(a~fB3!N<8tM#G+XhlVGjrbMFvvoiUgNQJMAn6!!Yi#DdJP0G0?=CWd5#S%h8UH6;8bUYHp_Y<"
    "D+JnZsA<aYbL`C_2xu+wc$>@ygK6T60Ko#aK%B=p=sFc+vl3f{DI8ZT41NS$HG6voMbcT0;Tfz7*Q;2SE@6XMcN1J=M~P9-Qh2Y%"
    "t4K<N6m7>Y!AuE21rox@^vFbi*)RWNie_?gP4H|6oNr`rf(OwP>KyChd5Y?HL<KC-u?5n6Ly<AJdFVY?gRD|`onl(4W44awtN}Kt"
    "iQ1UGn|OqwqYUF9gC~;r`vJo#90#Y=MXgBgIN1(&&>qdR&<7ck2eZH|so=aaXgI3qd7iN3J4<0X$}o0@Xf_waoog$lnYI#{)u0V#"
    "V8?NW=%=<=2(HSQ*6Wo4CO8CuxpA#=9AyZWWCLEsfq1HPv@!@RiVqS-BJ(ssnp-uDYqLE?fqZKZG?~3?oA4U@FI&pLOVGC#CR%@B"
    "tJk41+*TwInC3#RpKsQ;3Btc6pkRh3)MX+Gy%-jmQ03bL2|i1(Eif52AB_Y-&$CXU)BZbkdnB}@1Z_)svA0nz9JTLCAh9lID(w>u"
    "zImPC(W@jAz#?vbL$JD)VC@EHw6#k3SXXtJU~cBRu))CYxdiL&4Iu~d>FCGt%hujDM0JWExdQ7qnSh!wU}*>OAu;NeQy*}UonD$Q"
    "fLd(BwxiP78-02h|DghPF0hXGE57ssJl5Kad-nWwe6P2tWu*=29y!r=tYpThIG3%ZVx;5v(VAGjNs*%sxtOi^nsXl@{?{{Y!rE#4"
    "ZaqQ-v@i<W7wN$UDt}Ftbx+6s@*MR0@ZqzmdQzz1GoV94(Q##TwgX}c^^5S(^3+8%Ku7a_MJhV%PUWRxMRYm{|A<v}W^AsuN_$&W"
    "Djv=Fh+%H@>+r=Y2lf;cX0VaNHd$KmK~r4<TaO(bhKJmvt+o#DBe6u{Us)NouXV%VPQu$RG^3i<5pk#tvBDRqwd{$9N1Nhd_-v?r"
    "^hs7@dMmt~UN9clOr0BvC*iFc$LfiR_kr_GDG*I?JkdDyxCkGNpl2Fwoyk~NWN<e!Ejpe0`)PQ8w2bfQWIRhHvLXTNU|rNuo+;UH"
    "!&}b)PzQTAJpmxsrMz0t8<U__f2Ev;FDCK^NL7q`>HjM7oEgju)?fwXark0@S%hTN<siPo>y;c`IY}Q+4jhJ0+s6r`ug(BssgN$)"
    "#;7(>EC<m&>6NseFwWCuT-q=R9cWjv`wqv^5uIT=!Zy5f1k*{sQ}fgfS{dVw@1uK~D;cB((pmHKMLK~#&8V@${4{#A6d{@#qw1Pq"
    "U;^&~o$dZB<1l))*>=o8pwV*{JdWuP3GiF%L3EF_1Caq9?!z=MGk|_<do)8>%XxHE<#i*cd*xjw$H(6J>=G>Ix6#8BJlgX#dVrB>"
    "fc4zwwXkx_NGF)if``wxF4LixJ_#h82KzJGX@dOyD0taUV0Z(rv%e~rMFfmqc~Hfu568i~MF;CJtt+Z`{R%FIY-LO)+tTSExQ$d3"
    "$7uR(8uwhWC2T4fIAcb38oNH8N)$x&#}!)u1<+$Us+4{jyBIDKlkMlFjKXN38;Bjv?QQR44?8X4a)ONxzMw_TDC{M`8)Kbt6g!#`"
    "VyZ~@Nnh=>ZmRa$d7sA)=72;xRvnU9QA4n&w1LQ_9LCNYoM!))9s-|xJ?h<!-f4rXx3PKPXibE?p~r1<u9PCPM<bNY{5^}^AO9m*"
    "y;I8`zE&N<f@VIT&L735GFCUDxOwrHfma7Pp`!=qrlZ)^#Iy(}xd{ZgVo&*_n0%VJBxkX$bydk@U|6m<p$5tuumL?lhq2oyKQ7_a"
    "ESuVoD>mCmjL0QD8CS9CaA35o{YlaMMq~6|TBO`hV_U{aX9G7Kcs}~{=Kj`A!9R)}O`wQyJzJx)1d|NnnT}<Lu{U{DhG5e*Dn0Uy"
    "mta<(i-+yXNoZyp#XB8%nepVPHnx5o%E!Ku&O&b|fl0@&P{=^b1C&~4-<)qk%dEg-)9SF50bK=9fX0T8L)&&;rh;@_xr`G0S7^-1"
    "s=~9-o253X#%5NWx%XB&ei`?F5c;tenudBbjSVWaesMI7o1}0NTB<<^aH6LcrD@q`(rq#I>%e~qZBE6<m90c6bK*d046tv{v(VYY"
    "{#d@WNEJ{p{Dukx!wP^cr=evU&WlxzgB4m}(`0sO<MuoYZB2y{unoat0hwu2vuTRLS?K7|eekX=P<fJtXxozs<1}>M?m)wEjyic`"
    "i-=)ZUSg>5G<5K2{-DS)d0}g6xrJhG>22sND-)XR{2(yF02g+P{f<H#10ZZ8B}u9s6QrF_wDBmkCliN>Y8XpY1_Hp6)M*5nJ&i9y"
    "R~x=mZJ$<XPT^*BWgBrFh3?kW!`P@D@}H(5<zNHu?=rN!NOVI~%|<D-@NytWMQ=|3Fmv<A(A(|1v*BR3P_a+nAklalI_=Qa@Qf<>"
    "n=t5NEWtnA^xd=29;XuBT{YRp(pB+TWr!o+h7Lx1%E_J3GL!`gkj<4i3tgD3Z#YXaEKq?mv7o1I{B<4~<~HtG{L%t#RoHpiu3_hq"
    "MbE@TeR5Na^bhWxGx2d`<^?~H`>LFK6<H=qAW&3gzKP5;LS)FydP{@%M5Q0cX=K`Y8eYJ@Ru2nSN7?SL{W5Yfin8k4H(bkWvNNz%"
    "bLWv&y~PQg4W!!iHL<!p?rBGnnbQ6soU9BJR4q0&84qsO#BpR{8UlkOlWQrr4NO8fVV_0zj6FbnBI}e<wa=-ZXbRynay4*btts3a"
    "dfPEo6Q}iU@i=leUvcdWxHp7(4EEH`=aDB9>J|G+9hnta_%xJ(l<Us}iyBz56Xj%~OIId3&e87z3l2eGUK;4hEyo|_E^sq^5RTOf"
    "3`C2r$FOGWD6mDZ)jV@mR(J?8Nk`^?6<DQSbWw>rS&qQnn4@wRSiC!Cc?LJK+{3!9c_MF=qrhxJKZWrKt<<gRi7PCKv5mXHo55GS"
    "(a<}numZ$Z?*i*Cz$XyGl9Y9&1#@F;9(NkJehQDYx_AmKFU@9V%X#3&z;@Yf2EFaIniS8{*LD|J?rjApPXc4JZa%ul36BE@JE#;n"
    "V=8d{kOLmTP2jc0F$`TYdqj0Mil@sN_`V3N>N>`m$$^{9ucv{G$AK$j*YxU(#-Uf>3RP~{HGW>im0Fs?t>U<<MRzj^ui_RvpcFmI"
    "E3RJi=H*z;bR1W8VO_cCE7#O=FzuyW#T6<BZ%tn~a7OmsWXSM+T!vP~To~9L`?3jm$n3Ai<Ilqa_ka-QtA<;i2T=M=*kPbo5zIhg"
    ")pN;aquhk;b|=XcUD&(k$tYklG~zI9wfS_GDpX<B#i?8Re-XAAjFmNr+15cppO!~gwTH8?CT3-w53;IIt(vIQtqNaZ!(r59v+0Z!"
    "vZ`sF$2Nexh$<C!+s3+zs>Z{^>TAbQCAp?=gp;(!T64EJsh>wp)7BuyL{@$7+__w8_#8)-z@2`Mnv57R<Yq;4zKV)|J~vLEn)u4i"
    "B)fPKbvxW=QRWm?PFxew%zCq(1hqN{G<FsOZ3QjD(`-83dC=`SpFv+&F?&!6ONM_Qbi2oAdD^a^>ST#VC)V6~&}<`k7)A;z!UqDL"
    "a2b^TPv=%`&{hfz_Vb|0dh+!e;GSv%gfL#Sb_~Zsqn*}anKWSV>k&Yqb`f;_C;h<0(oKuksDgACl;&t+x2#{*sFD%RgT`qai;P<W"
    "1)_|=Sj+cu(Ctx?qhBdQjVX^`9R`g%D9l2?QDE97Tc(}|?RJ;QqPVZ1GB$&9E>_xc(6()o>AzGB&1D=jdb|rtRY@%d1=VX?O^r4$"
    "f>t{}q)8n}XOA@7_949p3U4D#O2>r;AI;Eq5wzI5A-Mru0_ciNW#K$%ws_dCVzt0^pedIwgYroOzo~v>=<@C6>L;@v62i@@Y44<A"
    "4^<P=RZwV>v}y$2O6VQr#d#bwT9}&}_i16x3g(yJ1!bwOxC~<Iq%2Zt-UO{Sz|ym?*}L_}N%i17Xt0lP0(4C$B4Nl_<6Tf{)s^?D"
    "Mi5g)Z5z&mZV@WTRmB9N((Ooj6Vupez4%nWNUj`R+)!g{(e<qrQ*e}Gb@o+E_EVhL3$lLO?i|Jp#IzS~<Gbt9K(#CRJmyb>TaFRh"
    "^(FYbC4S;fOu9gm@2<x(O(VE(V#c<8gA`Lsb=?S@)0k~5hZEgz@&1$7|8W%)_ti*=qCh9{EZbd7y9M#SgWkeaRXvZn6@V#HhA$x6"
    "0GXAWn3$slKbjCqyO}FDArVw%t`LA#&i&~sBwJmoGJ=LA1~u}<4PQRCQsID)eVHxa!&OLzIun-%#d6+Gau*@ZkLL0WwP>di92X(C"
    "4H|1Eu2ASi+Eqw=Kqx~M%&pS)Iy()StyaU_qvC4UJsois(x$oGL_;!2?4I&XNJFXVYJwH(bh__C+B<>wu$q_+(0sZIX}fuDbu7M6"
    "99%p-$+nWsy9DW@TJ&KwT!f^@)BPzWcQY6MDx^KO^eLrei8M&pCAtYo`$e_26;hkUU|s!1NGPqP`%?-cN+tU)WZ&F=g{=4xa9X?x"
    "SvRCxAsf(oj&;W&qmj6oc@dmCk#@v#6_UeN_NNpUDW}_z29{5~iEtvol{n_BkVY3XwX6eIGPL$8B;sL7aB2k&#CZ2zNVub{JtA1g"
    "Xe#7YNRC*7iq(orrrB8JBBa5_Ap3PxvB=~yqz4PRi6U$Yjxje8J@n^$NYE9F7jGgWnx*Jhp+dn7xQeJkGy`HH13+8pSMl_tRj!NR"
    "256R!<JlX0awykez_dlcML5ai*<NS{1sl4naH`{0Uyb@1h+}TTseqkW5!S84P)xlER}e1~P6Nd4G90+e{DiCdH<S9`giA&dDV!Wr"
    "!ezK<qK?AJWVl_1gNvD;aP@c7%3p*7M8bEKDR>HZ(O^UJRb?VI+FdlJZ}Jn3iq%E5W<-~wY1<U;qE&OI98G_^j#hDolV=*|fQx9%"
    "kHjZh`rRne7tv^E`wo$_!@Q4H+Y_y}yJ*Qes2wfk>uAZVY~DUIx6wG&60MHAXwgP#J6ihf%lw;Qdmoj}1HTQ{{Ht;Bx(a5)p(j|H"
    "x4~xHv1YpsW#>kKa<`#qWmL>5E<=SK=nsGE@4r9)^H++0{nvlbb^63vtN^&yJ9_A>Crog~oB(q((P>)H))2r&oN5%MsDC4uyaHTU"
    "uxw4MrI}@y6VYg9&BA5I8FQC>MDsvR7C!Q2#cZK?bg(m-I5k1HjtJ`HXPq}|6}6*wDfjCfYEMQ?<qDpFjmG+bAQZ+rtM)8CbgyMC"
    "w7qvJ?SgpvBMFDH{>C~cj9ypv83dx6N&ba%t#=ZHPQH8S0L`)(SAy5$o;f9VSo`;kA8IZ7W#SOnQ`RBkYbM;LV;WTKa-4X6RsMNa"
    "Hjz~1O&N>KieTCdz&w)6#@cmgU5|_!5>eXX3am=y&b0vn?Nvn_T3>u<#By!CL`7bI*7X@97+*Y0^{;rxH)O@)PO5sUPcPh}_A@Co"
    "{qE~Jh|rtXVMokZ852@smN-~cRB6J}thn8F^@&muq+VkUmG)DEJKBrPZ&L@Msy?FrtLs}!cpU2d`}0>yy5rQf8Cdr4G|C|yhJVOd"
    "eCQaregOTfb!IHuCvFIQNT`}Q<KTn%28Ka`__r>+tS6Ipe7UIYwhr%%T<Kqx0I4FWwO!U9<<YCVd;QG#gbP}t;aJV7OP0DW>{xf-"
    "P!+!g4cEx&41u#Mi9Kl4Xi96fzIYS)L29htWR}+fXssVXbhoUj)peif?i=da&(OrU%o<>vRh&89)=(T}SsrzH8u#5k-Hl*`I)wWH"
    "v9ZJNUYAf)$4TE)$8`PZss#)n!XSS&%*5>{?Xhk@kv!Jt)rq-GeekFuItd+`Hlyn?SED*gyDTlp(9<g9o2p4&6jK5CH1QnQZO&ad"
    "MATU~oV2*>(bPQqy3;g0m_otmVtoYp0z}Ym>lPDtdfj63<5@pG?dEkk<@A?BfR4O=@hLkau=VQ$!j;b&N?SLTMt0XNlo?p6vR7UI"
    "Wmtb(H?z1|q3C|g>wXjE7usvV1rMBqbQx$LC7~0xP8UTgc95pvG4!wWqh>o-iq4f-&-5_zTj&ASh#-%7(%b}gU3zr1BJ0cOVZ%6%"
    "7K;L`g`aQIG{B_iMITK9gCwe9l2CPh7fp9{yiXVz(Eps<_aX@vod*9xPw3#OdyEQ_DzgcQwfe4j=B11mpIRN**@&jAmxas0vBJa!"
    "7b`+wLslts1%@Af(6<~mwPowb{9=N8lqPJk22KUvo=Sgay?L0&7|3>-ag&CFPpnnUyU)8u2Zmt%Y7<w!Vbw3LIJp9>E~V1ruGUP?"
    "&a6|juYKs#Rkii-BY?>hL-+N53SBor)k{a0L#OB>#!-{Y-w@+nUI=<}_z_C!zVX#{$h3y^(4_U5CJc26<yFI4pH4<aK|WaPmK=KB"
    "XjCf8X-6)`EBty;q>@;lLN;DP+N^6KufZ{(@u;7(-k&RGWqfb_3PW{k8TCn2Etp3DcOVzcwZLgP3!3;`3!DHVHG@48w{!h+O$(ep"
    "=XzfW?bbE7I;K{qnIvePMI5=cyshuG{<?1CkdW1_XH<le&?T>u@xY{wi8qWqjVpFB6JwvwHVpDgOnnrVIT^UEi;2Q31MXSxZ>;M}"
    "k<(C=f(Aewe#jM%`&fs@4PxW=j7{duJXu<Dd(ni`dc?AqIV!rNfgGMu^q2L}$+>W?iUXUWf-HJ1Wt!bs9|lbI&=0k~q&}|x6M+1B"
    "CKAtt9+#4(F-+?h(B)nWS>qb>6!jqO*7}y336j@qvXzd;tirl*atdmag68!)Y#6At8Fa@r-ErC!bvaO1EHov{hu(mr2d3=n-E0Io"
    "4I~YQ#+i6e2E0M0R@wEwmzAt!JnN}v)(dCnByeIbl~qn`u(iq!Zaa825<3>;I_uR_Ig&~+9rXKX#9OPJpdITguDAWV%Hk%(4C0{p"
    "$gUyKt_k3^FIZo;C)v68qUv>52XU=(eSOX$5016UNoKm<!t4JZ(B~##{<VT@eWU%fHjS+FK~mzi%3-afpAgQB%2P4obRO*~z5Yk*"
    "ta2&|$ukohtFFO!c@wJIz1|@at5bdGwUPvOSICK?7HTbT5p#g*Gen&*bJqSVaNA*rw7wy?9sZk9cWVJNt2e&xLE4a9vKfRbSTC8~"
    "l$|(igvO{_VaP{L6j}@XLS8`wzGyaL>zdh+kG0<C8FKA<({&qXNWr(ZA@I-Jz&~rPuzH0LoEq24kQvP?d=@FZ+TZ{C_x}M8c^UK"
)


def helper_factor_ticks(coefficients, count):
    """Round the phase helper with its common factor of pi removed."""
    order = 2*count
    high_grid = 1 << 240
    tick_grid = 1 << 80
    den = math.lcm(*(x.denominator for x in coefficients))
    terms = [(2*j+1, int(den*x)) for j, x in enumerate(coefficients) if x]
    state = [0]*order
    for degree in reversed(range(order)):
        numerator = [0]*order
        for power, weight in terms:
            for n in range(power, order):
                numerator[n] += weight*state[n-power]
        state = [v//den for v in numerator]
        if degree % 2:
            j = degree//2
            mid = math.comb(2*j, j)
            state[0] += high_grid*mid*(mid//(j+1))//(4**degree)
    # The coefficient error increases by at most two high-grid units per
    # Horner step since the sum of absolute input coefficients is at most one.
    assert sum(map(abs, coefficients)) <= 1
    out = [round(F(state[2*j+1]*tick_grid, high_grid)) for j in range(count)]
    assert all(abs(state[2*j+1]*tick_grid-y*high_grid)+2*order*tick_grid <= high_grid
               for j, y in enumerate(out))
    return out


def main(lean_tail_budgets=False, energy_dir=None, ticks_out=None):
    if ticks_out is not None and energy_dir is None:
        raise ValueError("Coefficient export requires the reconstructed energy tables.")
    compact = {}
    if energy_dir is not None:
        lean_tail_budgets = True
    root = Path(__file__).resolve().parent
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    workspace = tempfile.TemporaryDirectory(prefix=".harmonic-", dir=root)
    q = Path(workspace.name)
    env = dict(os.environ, TMPDIR=str(q), CLANG_MODULE_CACHE_PATH=str(q / "modules"))
    order = 610
    bins = 96
    degree = 16
    cap = 3 * degree + 1
    U = 1024
    E = 2**16
    W = json.loads(zlib.decompress(base64.b85decode(V.UPPER_DATA)))
    wt = [
        130630882,
        0,
        0,
        12863778,
        0,
        0,
        0,
        1090568659,
        90185347,
        52958945,
        0,
        0,
        27090733,
        12181797,
        6528273,
        0,
        0,
        69248342,
        7256820,
        33514073,
        69764762,
        136159403382,
        419968545941,
        155892414103,
        0,
        113900163668,
        172476680496,
    ]
    edge, coeff, signed_shift = json.loads(zlib.decompress(base64.b85decode(DATA)))
    assert len(edge) == bins + 1 and edge[0] == 0 and edge[-1] == 6 * U
    assert all(type(a) is int and a < b for a, b in zip(edge, edge[1:]))
    assert len(coeff) == U + 1 and all(
        len(c) == 2 * degree + 1 and all(type(v) is int for v in c) for c in coeff
    )
    assert all(
        len(d) == bins and all(type(v) is int for v in d) for d in signed_shift.values()
    )
    cc = V.POLAR_SOURCE

    def edit(a, b):
        nonlocal cc
        assert a in cc, a
        cc = cc.replace(a, b)

    edit(
        "const I Q=",
        "constexpr int limit="
        + str(cap)
        + ";\nconst int edge[]={"
        + ",".join(map(str, edge))
        + "};\nconst I Q=",
    )
    edit("for(int m=0;m<=N;++m)", "for(int m=0;m<=std::min(N,limit);++m)")
    edit("for(int m=1;m<=N;++m)", "for(int m=1;m<=std::min(N,limit);++m)")
    edit("int den2=den*den;", "int k=edge[i];int den2=1024*1024;")
    edit("ex*i/den", "ex*edge[i]/1024")
    edit("v0[m-1]*i*inv[m],prec)/den", "v0[m-1]*edge[i]*inv[m],prec)/1024")
    edit("((i*i-(2*j+m+1)*den2)*v", "((k*k-(2*j+m+1)*long(den2))*v")
    edit(
        "(2*i*i*v-(2*j+m)*den2*jv)/(2*(j+1)*den2)",
        "(2*k*k*v-(2*j+m)*long(den2)*jv)/(2*(j+1)*long(den2))",
    )
    edit("((j+m)*den2)*pr)/((j+1)*den2)", "((j+m)*long(den2))*pr)/((j+1)*long(den2))")
    # Each row of the input angular table contains exact signed dyadic Fourier coefficients.
    a = cc.index("Mat angular(")
    b = cc.index("I dot(", a)
    cc = (
        cc[:a]
        + """Mat angular(int N,int L,int bq) {
     Mat res(2*N+1,std::vector<I>(bq+1));
     for(int m=-L;m<=L;++m)for(int j=0;j<=bq;++j){
      std::cin>>res[N+m][j];need(std::abs(res[N+m][j])<=Q,"coefficient");
     }return res;
    }
    """
        + cc[b:]
    )
    edit(
        "I D=I(std::abs(d[j]))*2*den,S=(2*i+1)*32768LL",
        "I D=I(std::abs(d[j]))*2048,S=(edge[i]+edge[i+1])*32768LL",
    )
    edit("std::atomic<int> next(1-N)", "std::atomic<int> next(-na)")
    edit("if(m>N)break", "if(m>na)break")
    src = q / "harmonic.cpp"
    binary = q / "harmonic"
    src.write_text(cc)
    flags = shlex.split(
        subprocess.check_output(
            ["pkg-config", "--cflags", "--libs", "gmpxx"], text=True
        )
    )
    subprocess.run(
        [
            "c++",
            "-std=c++17",
            "-O3",
            "-pthread",
            "-DUSE_GMP",
            "-Wno-deprecated-literal-operator",
            src,
            "-o",
            binary,
        ]
        + flags,
        env=env,
        check=True,
    )
    prec = 5 * order + 240

    def base_table():
        H = 1 << (prec + 180)
        n = 1
        while 36**n * (1 << (prec + 185)) >= math.factorial(n):
            n += 1
        assert n < 4000 and n * n * 3**36 < 1 << 170
        out = []
        for i in edge:
            t = H
            ex = er = 0
            for k in range(n):
                sg = (-1) ** k
                ex += sg * t
                er += sg * (t // (2 * k + 1))
                t = t * i * i // ((k + 1) * U * U)
            out.append(f"{ex >> 180} {(i * er // U) >> 180}")
        return "\n".join(out) + "\n"

    def invoke(args, inp):
        return subprocess.check_output(
            [binary, *map(str, args)], input=inp, text=True, env=env
        )

    radial = q / "radial.bin"
    base = base_table()
    invoke(["radial", radial, order, bins // 6, prec], base)

    def audit_radial_cells(path, order, base, prec):
        """Check selected table entries by the ordinary Laguerre polynomial sum."""
        import struct

        H = 1 << prec
        nr = bins
        endpoints = [tuple(map(int, l.split())) for l in base.splitlines()]
        cases = [
            (0, 0, 0),
            (1, 1, 16),
            (4, 3, 32),
            (11, 5, 50),
            (21, 7, 78),
            (order // 3, 13, 38),
            (order // 2, 29, 60),
            (order // 2, 48, 94),
        ]
        with path.open("rb") as src:
            assert struct.unpack("=ii", src.read(8)) == (order, bins // 6)
            for n, m, bin0 in cases:
                if n >= min(order, order + 1 - m):
                    continue
                i = bin0
                u, w = endpoints[i]
                v, t = endpoints[i + 1]
                j0 = (u - v - 8, u - v + 8)
                j1 = (
                    (edge[i] * u - edge[i + 1] * v) // U + t - w - 64,
                    V.ceildiv(edge[i] * u - edge[i + 1] * v, U) + t - w + 64,
                )
                moments = [j0, j1]
                for k in range(2, 2 * n + m + 1):
                    low, high = moments[k - 2]
                    q = U**k
                    ar = edge[i] ** k
                    br = edge[i + 1] ** k
                    moments.append(
                        (
                            (ar * (u - 4) - br * (v + 4)) // q + k * low // 2,
                            V.ceildiv(ar * (u + 4) - br * (v - 4), q)
                            + V.ceildiv(k * high, 2),
                        )
                    )
                lo = hi = 0
                fac = math.factorial(n)
                for k in range(n + 1):
                    a = (
                        (-1) ** (n + k)
                        * (fac // math.factorial(k))
                        * math.comb(n + m, n - k)
                    )
                    h, l = moments[m + 2 * k]
                    lo += a * (h if a >= 0 else l)
                    hi += a * (l if a >= 0 else h)
                unit = 1 << 90
                d = math.isqrt(unit**2 * fac * math.factorial(n + m))
                low, high = V.interval_product(
                    (F(lo, H), F(hi, H)), (F(unit, d + 1), F(unit, d))
                )
                offset = 8 + 8 * (
                    sum(min(order, order + 1 - j) for j in range(m)) * nr + n * nr + i
                )
                src.seek(offset)
                center = F(struct.unpack("=q", src.read(8))[0], 1 << 50)
                assert high - low < F(1, 1 << 51) and center - F(
                    8, 1 << 50
                ) <= low <= high <= center + F(8, 1 << 50)
        print(
            "Independent incomplete-gamma and Laguerre cell checks",
            len(cases),
            flush=True,
        )

    audit_radial_cells(radial, order, base, prec)
    print("adaptive radial table completed", flush=True)
    table = []
    for c in coeff:
        # v=sum(c[k]/E) z^k, |z|=1. The coefficient norm of v conjugate(v)
        # bounds |v|^2. The returned polynomial v (3-|v|^2)/2 maps |v|<=2 into the disk.
        q2 = V.product(c, c[::-1])
        assert sum(map(abs, q2)) <= 4 * E**2
        pr = [-v for v in V.product(c, q2)]
        for i, v in enumerate(c):
            pr[i + 2 * degree] += 3 * v * E**2
        assert V.Q % (2 * E**3) == 0 and len(pr) == 6 * degree + 1
        table.append([int(v) * (V.Q // (2 * E**3)) for v in pr])
    mode_input = "".join(" ".join(map(str, col)) + "\n" for col in zip(*table))

    def run_row(i):
        _, kind, data = W[i]
        if kind == "pure":
            polynomial = list(map(F, data))
            if ticks_out is not None:
                compact[str(i)] = {"signed": helper_factor_ticks(polynomial, 360),
                                   "positive": helper_factor_ticks(list(map(abs, polynomial)), 360)}
            if lean_tail_budgets:
                signed = V.pure_prefix(polynomial, V.PURE_ORDER)
                positive = V.pure_prefix(list(map(abs, polynomial)), V.PURE_ORDER)
                prefix = [F(value, V.SCALE) for value in signed.a]
                tail = 1 - F(sum(positive.a) - positive.e, V.SCALE)
                return prefix, tail + F(signed.e, V.SCALE)
            return V.pure_certificate(polynomial, V.PURE_ORDER)
        par, _, num, radius = data
        n = min(order, num)
        delta = signed_shift[str(i)]
        inp = mode_input + " ".join(map(str, delta)) + "\n"
        if energy_dir is None:
            T = invoke(["project", radial, n, bins // 6, 3 * degree, U, 3], inp)
        else:
            T = (energy_dir / f"energy{i}.txt").read_text()
        en = [list(map(int, l.split())) for l in T.splitlines()]
        assert len(en) == n and sum(map(sum, en)) * 100000 <= V.Q**2 * 100001
        a, b = map(F, par[:2])
        D = math.lcm(a.denominator, b.denominator)
        out = invoke(["compose", "unused", n, D, int(D * a), int(D * b), *par[2:]], T)
        v = [F(int(x), 10**36) for x in out.split()]
        if ticks_out is not None:
            compact[str(i)] = {"angular": [round(x*(1 << 80)) for x in v]}
        # Direct polynomial expansion independently checks the first seven outputs.
        check = [F(0)] * 7
        for j, line in enumerate(en[:7]):
            for d, energy in enumerate(line):
                p = [F(1)]
                for fac in [[1 - a, -a]] * d + [[1 - b, -b]] * (2 * j + 1 - d):
                    p = V.product(p, fac)[: 7 - j]
                factor = F(energy, V.Q**2) * par[2] ** d * par[3] ** (2 * j + 1 - d)
                for k, c0 in enumerate(p):
                    check[j + k] += factor * c0
        assert all(0 <= c0 - c1 <= F(7, 10**36) for c0, c1 in zip(check, v))
        if lean_tail_budgets:
            tail = {
                (F(114,125), F(3,250), 1, 1, 610): F(856,100000000),
                (F(3,40), F(1,40), 1, -1, 173): F(86,100000000),
            }[(a,b,*par[2:],n)]
        else:
            tail = V.hardy_tail(par, F(radius), n)
        if energy_dir is not None:
            return v, tail + F(n*n, 10**36)
        return v, tail + V.angular_amplitude_error(
            n, bins
        ) + F(n * n, 10**36)

    centers = [F(0)] * order
    err = F(0)
    for i in [i for i in range(len(W)) if wt[i] and W[i][1] == "phase"] + [
        i for i in range(len(W)) if wt[i] and W[i][1] == "pure"
    ]:
        v, e = run_row(i)
        w = F(wt[i], sum(wt))
        err += w * e
        for j, c in enumerate(v):
            centers[j] += w * c
        print(i, W[i][1], len(v), float(v[0]), float(e), flush=True)
    lead = centers[0]
    if lean_tail_budgets:
        # The exact lower endpoint proved by Harmonic.Leading.mixture_leading.
        lead = F(999999,1000000) * F(7119744349,10000000000)
    if energy_dir is not None:
        err += 609 * F(29, 10**11)  # Harmonic.angularCenter_error for the whole mixture.
    gain = lead - sum(map(abs, centers[1:])) - err
    print(
        "combined",
        float(1 / gain),
        "absolute prefix",
        float(sum(map(abs, centers[1:]))),
        "error",
        float(err),
        "strict comparison",
        F(140457, 100000) * gain > 1,
        flush=True,
    )
    if F(140457, 100000) * gain <= 1:
        raise ArithmeticError("The finite-mode witness missed the target.")
    if ticks_out is not None:
        ticks_out.write_text(json.dumps(compact, separators=(",", ":"), sort_keys=True)+"\n")
    workspace.cleanup()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-tail-budgets", action="store_true",
                        help="use the Lean leading enclosure, contraction, and uniform tail estimates")
    parser.add_argument("--energy-dir", type=Path,
                        help="read the energy tables from verify_angular_grid.py and use the Lean rounding budget")
    parser.add_argument("--ticks-out", type=Path,
                        help="write the reconstructed normalized coefficient proposals on the 2^-80 grid")
    args = parser.parse_args()
    main(args.lean_tail_budgets, args.energy_dir, args.ticks_out)
