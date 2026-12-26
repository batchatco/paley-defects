# Source from lean/ after fetching the pinned Mathlib build.
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0 LEAN_NUM_THREADS=2 MALLOC_ARENA_MAX=2
: "${MATHLIB_DIR:=$PWD/.lake/packages/mathlib}"
export MATHLIB_DIR
paths=("${BUILD_DIR:-$PWD/.work}" "$MATHLIB_DIR/.lake/build/lib/lean")
for path in "$(dirname "$MATHLIB_DIR")"/*/.lake/build/lib/lean "$MATHLIB_DIR"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d $path ]]; then paths+=("$path"); fi
done
export LEAN_PATH="$(IFS=:; echo "${paths[*]}")"
