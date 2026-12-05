"""Write explicit rational weights with a common denominator for each identity."""

import argparse
import json
from fractions import Fraction
from math import lcm
from pathlib import Path


def pack(source, destination):
    data = json.loads(source.read_text())
    for entry in data["identities"]:
        if "weight_denominator" in entry:
            continue
        weights = [Fraction(value) for _, value in entry["weights"]]
        denominator = lcm(*(value.denominator for value in weights))
        for row, value in zip(entry["weights"], weights):
            integer = value.numerator * (denominator // value.denominator)
            assert integer > 0 and Fraction(integer, denominator) == value
            row[1] = str(integer)
        entry["weight_denominator"] = str(denominator)
    data["weight_format"] = (
        "positive integer numerator / per-identity weight_denominator"
    )
    temporary = destination.with_suffix(".packing")
    temporary.write_text(json.dumps(data, separators=(",", ":")))
    temporary.replace(destination)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    pack(args.source, args.destination)
