"""Insert verified comparison values and replay statistics into the proof."""

import argparse
import json
from collections import Counter
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
from math import ceil, floor

ROOT = Path(__file__).resolve().parents[1]
F = Fraction


def up(value, places):
    return f"{Decimal(ceil(value * 10**places)) / 10**places:.{places}f}"


def write(data, destination, template):
    results = {e["id"]: F(e["bound"]) for e in data["identities"]}
    entries = data["identities"]
    uniform = next((e for e in entries if e["id"] == "kluniform"), None)
    universal = min(
        v
        for key, v in results.items()
        if key in ("kl", "outer") or key.startswith("klstep")
    )
    final = min(universal, results.get("kluniform", universal))
    one = (
        min(
            v for key, v in results.items() if key == "one" or key.startswith("symstep")
        )
        / 2
    )
    two = min(
        v for key, v in results.items() if key == "two" or key.startswith("twostep")
    )
    bounds = (1 + final, two, one)
    assert bounds[0] < F("5.286816985") and two < F("5.5") and one < F("2.6")
    gap_floor = Decimal(floor((F("5.286816985") - bounds[0]) * 10**6)) / 10**6
    table = (
        "| Quantity | R3 upper bound | R4 strict upper bound |\n"
        "|---|---:|---:|\n"
        f"| Covering $C_{{18}}$ | 5.416866 | **{up(bounds[0], 6)}** |\n"
        f"| Two-law $c_{{\\rm ent}}$ | 5.778036 | **{up(two, 6)}** |\n"
        f"| One-law $c_{{\\rm sym}}$ | 2.700822 | **{up(one, 6)}** |\n\n"
        f"The covering exponent improves on 5.286816985 by more than "
        f"{gap_floor:.6f}. "
        "The multiplicative constant in the covering count is 2. The entropy inequalities include zero distance."
    )
    rho = max(
        results["outer"] / F(data["c"]),
        *(v for k, v in results.items() if k.startswith("branch")),
    )
    klrho = max(v for k, v in results.items() if k.startswith("klbranch"))
    general = min(
        v for k, v in results.items() if k == "gen" or k.startswith("genstep")
    )
    families = Counter(n[0] for e in entries for n, w in e["weights"])
    nplus = sum(n[0] == "klplus" for n, _ in uniform["weights"]) if uniform else 0
    summary = (
        f"The common bootstrap uses {len(data['curve'])} directions and diagonal trial {data['c']}. "
        f"The maximum ratio, including the outer step, is below {up(rho, 12)}. "
        f"The certified common diagonal coefficient is below {up(results['outer'], 9)} "
        f"and the general coefficient is below {up(general, 9)}. "
        f"The {len(data['kl_curve'])} KL directions use diagonal trial {data['kl_trial']}, with maximum ratio below {up(klrho, 12)}.\n\n"
        f"The universal KL comparison gives a coefficient below {up(universal, 12)}. "
    )
    if uniform:
        summary += (
            f"The terminal comparison uses {nplus} uniform-only positivity rows "
            f"and gives a coefficient below {up(final, 12)}. "
        )
        controls = [
            e
            for e in entries
            if e["id"].startswith("klstep") and e["kl_cap"] == uniform["kl_cap"]
        ]
        if any(F(e["bound"]) == F(uniform["bound"]) for e in controls):
            summary += "The terminal witness and the universal control at the same input cap give exactly the same rational coefficient. "
    else:
        summary += "The terminal uniform-set search selected a universal comparison. "
    summary += (
        f"The file contains {len(entries):,} identities and {sum(families.values()):,} positive rational multipliers. "
        "The reported decimals round upward. The exact identities supply the strict inequalities in the table."
    )
    pair = min(
        (tuple(map(F, p)) for p in data["curve"] if F(p[0]) <= 4), key=lambda p: p[1]
    )
    outer = next(e for e in entries if e["id"] == "outer")
    control = min(
        (e for e in entries if e["id"].startswith("klstep")),
        key=lambda e: F(e["bound"]),
    )
    oc = Counter(n[0] for n, _ in outer["weights"])
    kc = Counter(n[0] for n, _ in control["weights"])
    summary += (
        f"\n\nThe common curve includes $({up(pair[0], 7)}, {up(pair[1], 7)})$. "
        f"The outer witness uses {len(outer['weights'])} positive multipliers, including "
        f"{oc['sub']} Shannon diamonds, {oc['bridge']} overlapping-flag comparisons and {oc['mix']} mixture row. "
        f"The strongest universal KL witness uses {kc['sub']} Shannon diamonds, "
        f"{kc['klself_match']} matched recursive moves and {kc['klself_mix']} mixed recursive moves."
    )
    destination.write_text(
        template.read_text()
        .replace("RESULTS_TABLE", table)
        .replace("REPLAY_RESULTS", summary)
    )


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("--data", type=Path, default=ROOT / "r4_weights.json")
    a.add_argument("--output", type=Path, default=ROOT / "R4_PROOF.md")
    a = a.parse_args()
    write(
        json.loads(a.data.read_text()),
        a.output,
        Path(__file__).with_name("proof_template.md"),
    )
