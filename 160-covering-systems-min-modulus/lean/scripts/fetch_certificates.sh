#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BASE_URL="https://github.com/aliuyar1234/verified-math-bounds/releases/download/v2026.12-covering-13224-lean4"
SUMS_FILE="$ROOT/SHA256SUMS"
EXPECTED_LEAN_FILES=12392
FORCE=0

if [ "${1:-}" = "--force" ]; then
  FORCE=1
elif [ "${#}" -gt 0 ]; then
  echo "Usage: $0 [--force]" >&2
  exit 1
fi

count_lean_files() {
  find "$ROOT" -path "$ROOT/.lake" -prune -o -type f -name '*.lean' -print | wc -l | tr -d ' '
}

if [ "$FORCE" -eq 0 ] \
   && [ -d "$ROOT/CoveringSystems/CensusRows" ] \
   && [ -d "$ROOT/CoveringSystems/SavingFarRows" ] \
   && [ -d "$ROOT/CoveringSystems/Round5" ]; then
  EXISTING="$(count_lean_files)"
  if [ "$EXISTING" -eq "$EXPECTED_LEAN_FILES" ]; then
    echo "Certificate shards already present ($EXISTING .lean files under $ROOT)."
    exit 0
  fi
fi

command -v curl >/dev/null 2>&1 || { echo "Error: curl is required." >&2; exit 1; }
command -v zstd >/dev/null 2>&1 || { echo "Error: zstd is required to decompress .tar.zst archives." >&2; exit 1; }
command -v tar >/dev/null 2>&1 || { echo "Error: tar is required." >&2; exit 1; }

if command -v sha256sum >/dev/null 2>&1; then
  hash_file() { sha256sum "$1" | awk '{print $1}'; }
elif command -v shasum >/dev/null 2>&1; then
  hash_file() { shasum -a 256 "$1" | awk '{print $1}'; }
else
  echo "Error: sha256sum or shasum is required to verify archive checksums." >&2
  exit 1
fi

if [ ! -f "$SUMS_FILE" ]; then
  echo "Error: missing checksum manifest $SUMS_FILE." >&2
  exit 1
fi

TMP_DIR="$(mktemp -d "$ROOT/.covering13224-fetch.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

while read -r EXPECTED_SHA256 ARCHIVE; do
  [ -z "${EXPECTED_SHA256:-}" ] && continue
  ARCHIVE_PATH="$TMP_DIR/$ARCHIVE"
  echo "Downloading $ARCHIVE from Release v2026.12-covering-13224-lean4..."
  curl -fL --retry 3 --retry-delay 2 -o "$ARCHIVE_PATH" "$BASE_URL/$ARCHIVE"

  ACTUAL_SHA256="$(hash_file "$ARCHIVE_PATH")"
  if [ "$ACTUAL_SHA256" != "$EXPECTED_SHA256" ]; then
    echo "Error: SHA-256 mismatch for $ARCHIVE!" >&2
    echo "  expected: $EXPECTED_SHA256" >&2
    echo "  actual:   $ACTUAL_SHA256" >&2
    exit 1
  fi

  echo "SHA-256 verified ($EXPECTED_SHA256). Extracting $ARCHIVE..."
  zstd -dc "$ARCHIVE_PATH" | tar -C "$ROOT" -xf -
  rm -f "$ARCHIVE_PATH"
done < "$SUMS_FILE"

COUNT="$(count_lean_files)"
if [ "$COUNT" -ne "$EXPECTED_LEAN_FILES" ]; then
  echo "Error: expected $EXPECTED_LEAN_FILES .lean files under $ROOT, found $COUNT." >&2
  exit 1
fi

echo "Done: $ROOT now contains all $COUNT .lean files (854,708,028 bytes uncompressed)."
