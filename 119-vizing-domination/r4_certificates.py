"""Verify the stored Round 4 universal domination bound with rational arithmetic."""

from fractions import Fraction
import argparse
from r4_verify_catalogue import run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=6)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    import r4_certificate_data as data

    if Fraction(data.MIN_PACKING) != Fraction(3, 20) or Fraction(
        data.LARGER_PACKING
    ) > Fraction(1, 6):
        raise ArithmeticError("unexpected conditional packing domain")
    result = run("r4_certificate_data", args.workers)
    if result != Fraction(1397, 2000):
        raise ArithmeticError("unexpected certificate target", result)
    return 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    raise SystemExit(main())
