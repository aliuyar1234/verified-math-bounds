"""An exact point of the counting relaxation before linear envelopes are taken."""

from fractions import Fraction as F
import numpy as np
from scipy.optimize import minimize
from r2_certificates import moment_cap


def values(v):
    t, x, A, B, O, h, z, loss, phi, Pw, Pb, Pa, I, Fy, J, Jy, PP, du = v[:18]
    e = 3 * t - 2
    f = 1 - x + z
    L = (f + 2 * x) / 2
    # E=2O+h+Fy makes the chosen maximum-packing deficit bound tight.
    E = 2 * O + h + Fy
    C = e - (2 - x) * z - A - B - E
    a = x * (1 - x) + B - A
    b = x * x + 2 * A - B
    w = t - x - A
    D = C + O + du
    S = t - a - C - loss
    P = Pa + Pb + Pw
    Y = f * x - Fy
    F0 = x * x - I
    boost = max(0, ((2 - x) * x - e - x) / (1 - x))
    mu = min(L * phi + D / 4, ((1 + z) * phi + (a + D) / 2) / 2)
    alpha = max(0, x * a - L * (x * x - PP) - x * D / 2)
    cons = [
        e,
        C,
        E,
        1 - f,
        f,
        a,
        b,
        w,
        S,
        F(7, 3) * h - loss,
        F0,
        B - F0 - du,
        min(A, B) - du,
        t - phi,
        phi - x / 2,
        2 * f * phi - S,
        f * a - Pa,
        f * b - Pb,
        f * w - Pw,
        x * S + f * du - Pa - Pb,
        (1 + z) * b + f * du + x * O - 2 * Pb,
        Y,
        Jy - (2 - x + boost) * Y + f * (e + x),
        L * Y + f * D / 2 - Jy,
        J - (2 - x + boost) * I + x * (e + x),
        z * t + L * (C + min(B - F0 - du, 2 * A)) + x * (du + O) / 2 - J,
        x * x - PP,
        (1 + z) * x + PP + D - 2 * a,
        a - (2 - x + boost) * x + e + x,
        4 * f * P - S * S,
    ]
    cp = max(0, 2 * a - (1 + z) * x - PP - du - O)
    cons += [
        f * S + f * (C + O) - 2 * Pw - Pb,
        (1 + z) * S + Pa + f * D - 2 * P,
        C - cp,
        z * t + L * (C - cp + B - F0 - du + x * x - PP) + x * (du + O + cp) / 2 - J,
    ]
    cons += [
        z * t + L * (C - cp + B - F0 - du) + (1 + z) * (x * x - PP) + x * (du + O) - J
    ]
    zc = max(0, cp - x * x + PP - du - O) ** 2 / x if x else 0
    for K, c in [(F(2), 0), (F(7, 2), F(3, 7)), (F(4), F(15, 28)), (F(5), F(103, 140))]:
        H = K * (1 - x / 2 - c * phi)
        W = K * (f - x / 2 - c * phi)
        cons.extend(
            [
                w
                + (K - 1) * f * phi / 2
                + (K + 1) * b / 4
                + (K - 1) * (C + O) / 4
                - W * phi,
                t + (K - 1) * mu - H * phi,
                2 * f * t + (K - 3) * P + 2 * (1 + z) * (b + O) + 2 * f * C - H * S,
                2 * f * (w + b + O) + (K - 3) * Pw + (K - 2) * Pb - 2 * zc - W * S,
                x * t - alpha + (K - 1) * J - H * I,
                K * a + b - H * x,
                K * (w - O) + t - a - C - H * f,
            ]
        )
        if K > 2:
            h0 = f - x / 2 - K * c * phi / (K - 2)
            cons.extend(
                [
                    2 * f * (w + b + O)
                    + (K - 3) * Pw
                    + (K - 2) * (max(x, h0) * b + f * du)
                    - 2 * zc
                    - W * S,
                    2 * f * (w + O)
                    + (K - 3) * Pw
                    + moment_cap(K, h0, x) * b
                    + 2 * x * (loss + C)
                    + K * f * du
                    - 2 * zc
                    - W * S,
                ]
            )
    if len(v) > 18:
        p, A2, B2, O2, z2, los2, E2, pw2, pb2 = v[18:]
        f2 = 1 - p + z2
        C2 = e + x - p - A2 - B2 - E2 - (2 - x) * z2
        al = p * (1 - x) + B2 - A2
        b2 = p * x + 2 * A2 - B2
        w2 = t - p - A2
        S2 = t - al - C2 - los2
        du2 = min(A2, B2)
        score = al + 2 * (x - p)
        cons += [
            f2 * S2 + f2 * (C2 + O2) - 2 * pw2 - pb2,
            x - p,
            1 - f2,
            C2,
            al,
            b2,
            w2,
            S2,
            E2 - 2 * O2,
            F(7, 3) * (E2 - 2 * O2) - los2,
            a - score,
            J + 2 * F0 - x * score,
            Jy + 2 * (f * x - Y) - f * score,
            f2 * w2 - pw2,
            f2 * b2 - pb2,
            (1 + z2) * b2 + f2 * du2 + p * O2 - 2 * pb2,
            2 * f2 * phi - S2,
            (1 + z2) * x + min(p * x, al) + C2 + du2 + O2 - 2 * a,
        ]
        for K, c in [
            (F(2), 0),
            (F(7, 2), F(3, 7)),
            (F(4), F(15, 28)),
            (F(5), F(103, 140)),
        ]:
            target = K * (f2 - x / 2 - c * phi) * S2
            cons.append(
                2 * f2 * (w2 + b2 + O2) + (K - 3) * pw2 + (K - 2) * pb2 - target
            )
            if K > 2:
                cons.append(
                    2 * f2 * (w2 + O2)
                    + (K - 3) * pw2
                    + moment_cap(K, f2 - x / 2 - K * c * phi / (K - 2), p) * b2
                    + 2 * p * (los2 + C2)
                    + K * f2 * du2
                    - target
                )
        ppc = min(p * x, al)
        cp2 = max(0, 2 * a - (1 + z2) * x - ppc - du2 - O2)
        L2 = (1 + p + z2) / 2
        right = z2 * t + 2 * (B2 - du2) + p * (du2 + O2) / 2
        cons.extend(
            [
                right + L2 * C2 - p * score,
                right + L2 * (C2 - cp2 + x * p - ppc) + p * cp2 / 2 - p * score,
                right
                + L2 * (C2 - cp2)
                + (1 + z2) * (x * p - ppc)
                + p * (du2 + O2) / 2
                - p * score,
                L2 * f2 * x
                + f2 * (C2 + O2 + du2) / 2
                + 2 * (E2 - 2 * O2 - F(3, 7) * los2)
                - f2 * score,
            ]
        )
    return cons, locals()


def search():
    best = 1
    for s in [0.03, 0.16, 0.28, 0.39, 0.45, 0.6]:
        v = np.array(
            [
                0.69,
                s,
                0.03,
                0.003,
                0.0,
                0.0,
                0.0,
                0.0,
                0.48,
                0.10,
                0.035,
                0.01,
                s * s,
                0.0,
                0.01,
                0.07,
                s * s,
                0.0,
                s,
                0.02,
                0.02,
                0.0,
                0.0,
                0.01,
                0.01,
                0.1,
                0.03,
            ]
        )
        res = minimize(
            lambda v: v[0],
            v,
            bounds=[(0.67, 0.75)] + [(0, 1)] * 26,
            constraints={
                "type": "ineq",
                "fun": lambda v: np.array(values(v)[0], dtype=float),
            },
            method="SLSQP",
            options={"ftol": 3e-13, "maxiter": 600},
        )
        if min(values(res.x)[0]) >= -1e-8:
            print("candidate", res.x[:2], flush=True)
            if res.x[0] < best:
                best = res.x[0]
                print("coordinates", np.round(res.x, 10).tolist(), flush=True)


if __name__ == "__main__":
    search()
