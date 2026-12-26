import Lean.Util.CollectAxioms
import PaleyBalanced
import ThreeCheck
import FiveCheck
import SevenCheck
import FourierCheck
import SixCheck
import PaleyAdaptiveAsymptotic
import PaleyCliqueLog
import PaleyCliqueThreshold
import PaleyFifteen
import PaleyFourteen
import PaleyBox
import PaleyDimension
import FrameCheck
import PaperCheck
import PaleyQuadratic
import PaleyTheoremOne
import PaleyCompression
import PaleyLocal
import PaleyReduction
import PaleyGrid
import PaleyDescent
import PaleyDefects
open Lean
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut mods : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod.toString.startsWith "Paley" ||
        [`TwoCheck,`ThreeCheck,`FiveCheck,`SixCheck,`SevenCheck,
         `FourierCheck,`PaperCheck,`FrameCheck].contains mod do continue
    mods := mods.insert mod
    for ci in data.constants do
      total := total + 1
      if ci.isTheorem then thms := thms + 1
      for ax in (← collectAxioms ci.name) do
        unless [`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError "Unexpected {ax} on {ci.name}"
  unless mods.toList.length == 163 do throwError "Wrong proof module count"
  logInfo m!"Verified {total} declarations including {thms} theorem constants over {mods.toList.length} local modules"
