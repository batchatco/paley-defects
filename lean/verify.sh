#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
BUILD_DIR=$(mktemp -d)
trap 'rm -rf -- "$BUILD_DIR"' EXIT
source env.sh
[[ $(<"$MATHLIB_DIR/lean-toolchain") == "$ELAN_TOOLCHAIN" ]]
rev=$(git -C "$MATHLIB_DIR" rev-parse HEAD)
[[ "$rev" == 56a005855ea17e0b0958f73ec801ae140b0a1679 ]] || { echo "Unexpected Mathlib revision $rev" >&2; exit 1; }
echo "Mathlib $rev"
lean --version
modules=(PaleyJets PaleyMultiplicity PaleyIndex PaleyCutoffs PaleyDefects PaleyDescent PaleyCRT PaleyRemainder PaleyRank PaleyWide PaleyGrid PaleySlices PaleyReduction PaleyLocal PaleyRecurrence PaleyShort PaleyCoordinates PaleyLift PaleyCompression PaleyRows PaleyBasis PaleyEvaluation PaleyEncoding PaleyPole PaleyDifferentiate PaleyLayers PaleySeed PaleyStart PaleyImages PaleyTheoremOne PaleyQuadratic PaperCheck PaleyColumns PaleyFrameBounds PaleySpectral PaleyFrame PaleyConference PaleyRealization FrameCheck PaleyFiltered PaleyRemainderCost PaleyEarly PaleySliceCost PaleyFold PaleySmallerGrid PaleyGridCost PaleyLine PaleyProfile PaleyBlock PaleyFiltration PaleyRect PaleyGenerators PaleyNormalize PaleyGrowingMatrix PaleyThirteen PaleyTrim PaleyReindex PaleyRecursion PaleyGridBase PaleyDimension PaleyBoxSlice PaleyBoxMean PaleyBox PaleyRaise PaleyRaiseGrid PaleyRaiseLayer PaleyRaiseMove PaleyRaiseLead PaleyRaiseRestrict PaleyRaiseRank PaleyRaiseSynthesis PaleyRaisePivots PaleyFourteen PaleyAgreement PaleyAgreementRank PaleyAgreementLift PaleyManyWeights PaleyFifteen PaleySeriesODE PaleyManyLocal PaleyManyRecurrence PaleyManyShort PaleyManyCoordinates PaleyManyLift PaleyManyConvert PaleyManyGlobal PaleyManyConstruction PaleyFiniteBudget PaleyFinitePlan PaleyFiniteGap PaleyFixedWindow PaleyFixedCharge PaleyFixedPlan PaleyFixedSchedule PaleyFixedClique PaleyCliquePower PaleyCliqueThreshold PaleyCliqueLog PaleyAdaptiveRoot PaleyAdaptiveStep PaleyAdaptivePlan PaleyAdaptiveRoom PaleyAdaptiveSchedule PaleyAdaptiveAverage PaleyAdaptiveGap PaleyAdaptiveConstants PaleyAdaptivePrime PaleyAdaptiveLog PaleyAdaptiveResult PaleyUnequalChoice PaleyUnequalSchedule PaleyUnequalLog PaleyUnequalResult PaleyPhaseDistance PaleyPhaseKernel PaleyPhaseRow PaleyPhaseSize PaleyPhaseResult PaleyAdaptiveAsymptotic PaleySharpRound PaleySharpWindow PaleySharpCost PaleySharpCharge PaleySharpMean PaleySharpGain PaleySharpProfile PaleySharpBox PaleySharpCutoff PaleySharpReady PaleySharpPlan PaleySharpEventual PaleySharpStart PaleySharpDefect PaleySharpRates PaleySharpCapacity PaleySharpUniform PaleySharpRatio PaleySharpTrim PaleySharpSizes PaleySharpApply PaleySharpCharacter PaleySharpClique SixCheck PaleyDense PaleyPower TwoCheck PaleyBalanced PaleyArc ThreeCheck FiveCheck PaleyRandom PaleyRandomBox PaleyExtreme PaleyTest SevenCheck PaleyFourierSum PaleyFoldFourier PaleySignature PaleyCosine PaleyGauss PaleyFourier PaleyFourierGram FourierCheck)
opts=(-j1 -s65536 -DwarningAsError=true -DElab.async=false)
cp "$here"/*.lean "$BUILD_DIR"
if grep -nE "\b(sorry|admit|native_decide|axiom|unsafe|partial)\b" "$BUILD_DIR"/*.lean; then exit 1; fi
cd "$BUILD_DIR"
for name in "${modules[@]}"; do
  lean "${opts[@]}" -M3800 -o "$name.olean" "$name.lean"
  echo "compiled $name"
done
# Each checker is a fresh process. Keep the transcript independent of scheduling.
replay_one() {
  local name=$1
  leanchecker --verbose "$name" > "$name.checked" 2>&1 || { cat "$name.checked" >&2; return 1; }
  [[ $(<"$name.checked") = "replaying $name" ]] || { cat "$name.checked" >&2; return 1; }
}
export -f replay_one
printf '%s\n' "${modules[@]}" | xargs -n1 -P "${CHECK_JOBS:-2}" bash -c 'replay_one "$1"' _
for name in "${modules[@]}"; do cat "$name.checked"; done
# Both audits load the full proof library in one process.
lean "${opts[@]}" -M8192 AxiomAudit.lean | tee audit.log
# A proof may need a strict subset of the three standard axioms.
allowed='(propext|Classical\.choice|Quot\.sound)'
if grep -vE "^'[^']+' (depends on axioms: \[$allowed(, $allowed)*\]|does not depend on any axioms)$" audit.log; then
  echo 'Unexpected audit output' >&2
  exit 1
fi
test "$(grep -c '^#print axioms' AxiomAudit.lean)" = "$(wc -l <audit.log)"
# Check generated declarations as well as the named results in the transcript.
lean "${opts[@]}" -M8192 "$here/audit/AllAxioms.lean" > exhaustive.log
grep -Ex 'Verified [0-9]+ declarations including [0-9]+ theorem constants over 163 local modules' exhaustive.log >&2
