#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -I -B research/check-gap-intensity.py
python3 -I -B research/check-gap-entropy.py
python3 -I -B research/check-gap-rank-words.py
python3 -I -B research/check-gap-word-shannon.py
out=$(mktemp -d "$PWD/.lake/gap-intensity.XXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research"
bin="$(lean --print-prefix)/bin"
lp=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$lp"
"$bin/lean" --version
for m in GapCarryTargets GapCarry GapCarryMeanTargets GapCarryMean \
    GapMeanScaleTargets GapPrimeScale GapTailScale GapMeanScale \
    PrimeSeriesTailBound PrimeSeriesCertificate GapTailWitness GapCarryPackets \
    GapPairTargets GapPair GapForecastTargets GapForecastWrapTargets \
    GapThresholdTargets GapForecastWrap GapThreshold GapSpreadTargets \
    GapSpread PrimeTupleSelberg PrimeTupleLocalCounts PrimeTupleKernel \
    PrimeTupleKernelCRT PrimeTupleGoodKernel PrimeTupleColoring PrimeTupleHarmonic \
    PrimeTupleCollisions PrimeTupleDenominator PrimeTupleSieveAsymptotic GapWheelTargets \
    PrimeGapDensity PrimeGapSieveRate PrimeTupleUpperBound GapIntensityTargets \
    PrimePairBandTargets PrimePairLoss PrimePairSupport PrimePairUniform \
    GapIntensity GapWeightMass GapIntensityLimit PrimePairBand \
    GapMangoldtTargets GapMangoldt \
    PrimeTripleTargets PrimeTripleSupport PrimeTripleUniform PrimeTripleLoss \
    GapSmallTailTargets PrimeTripleCount PrimeTripleMoment GapSmallTail \
    GapSwitchTargets GapOrbit GapSwitch GapSparseSwitch GapLogScaleTargets \
    GapLogSwitch GapLogScale GapLogTransport GapLogEquivalence \
    GapThinTargets PrimeMovingTuple PrimeDifferenceCutoff \
    GapPacketCode GapPacketSieve GapPacketUniform GapPacketThin GapPacketPairs GapMovingTail \
    GapCoverTargets GapCoverCode GapCoverCount GapCoverPacking GapCoverUniform \
    GapMovingCover GapCoverDimension \
    GapEntropyTargets GapEntropyFinite GapEntropyUpper GapEntropyLower GapEntropy \
    GapEntropyPhaseTargets GapTailParity GapPhaseInformation GapEntropyPhase \
    GapTailDecodeTargets GapTailDecode \
    GapBlockEntropyTargets GapSampleCost GapProductCost GapWordFiber \
    GapWordInformation GapBlockEntropy \
    GapPhaseCollisionTargets GapCollisionTent GapCollisionClass GapCollisionFinite \
    GapCollisionGain \
    GapMovingPhaseTargets GapAdaptivePhaseTargets GapCollisionRefinement \
    GapCollisionPeriod GapMovingPhase \
    GapPacketCollisionTargets GapCollisionEdit GapPacketRound GapPacketScale \
    GapPacketCollision \
    GapSignatureTargets GapSignaturePhase GapSignatureCollision GapSignatureRank \
    GapSignatureCompare GapRankTargets GapRankScale GapRankCode GapRankPacking GapRankLower \
    GapRankCeilingTargets GapRankCeiling GapRankMinimumTargets GapRankMinimum \
    GapRankWordTargets GapRankWord GapRankWheel GapRankWheelLimitTargets \
    GapRankWheelScale GapRankStrideTargets GapRankFixedTargets GapRankWheelLimit \
    GapRankStride GapRankMoment GapRankFixed GapRankLocalTargets GapRankLocal \
    GapWordSpreadTargets GapWordGrid GapWordCount GapWordUniform GapWordSpread \
    GapWordPeriod GapWordTrim GapRawStrideTargets GapRawCost GapRawStride \
    GapRawTrimTargets GapTrimCriterionTargets GapTrimCriterion \
    GapInnovationTargets GapFoldPeak GapFoldResidue GapWeightFiber GapInnovationStep \
    GapInnovation GapWheelModelTargets GapWheelMass GapWheelTilt GapWheelModel \
    GapWheelPosteriorTargets GapWheelPosterior GapWheelBudget \
    GapWordShannonTargets GapPhaseCode GapWordShannon GapShannonMoment \
    GapPredictiveTargets GapPredictive GapUnfoldedTargets GapUnfolded \
    GapPairRateTargets GapPairLower GapPairScale GapPairRanks \
    GapPairRetainedTargets GapPairRetained GapPairRate \
    GapPairLossTargets GapPairLifts GapPairScales \
    PrimeTupleVariableTargets PrimeTupleConstant PrimeTupleVariable \
    GapPairOrdered GapPairSieveRange GapPairSmallSets \
    GapInformationLayers GapPairAdditive \
    GapPairGrowingTargets GapPairPolynomial GapPairGrowing \
    GapPairLongTargets PrimeFactorialMass PrimeShortTupleTargets PrimeDifferenceMass \
    PrimeShortDenominator PrimeShortTuple GapPairExtendedTargets GapShortBudget \
    GapShortShell GapShortAtoms GapPairFinite GapPairExtended \
    GapSparseModelTargets GapIntervalTargets GapDenseLiftTargets GapStageTargets GapStageInput \
    GapBoundedChain GapLiftBase GapPackTargets GapLevelTargets GapScheduleTargets GapIndex \
    GapGroupTargets GapGroup GapLift GapOutputTargets GapCodeSum GapLiftPlan GapInterval \
    GapLiftInterval GapLiftCount GapLiftScale GapLiftSieve GapDenseLift GapLiftOffsets \
    GapLiftConverseTargets GapLiftAlphabet GapLiftShell GapLiftCover GapLiftConverse \
    GapLiftCriticalTargets GapLiftCritical GapLiftSharpTargets GapModelDigits GapLiftSharp \
    GapCoordinateTargets GapCoordinate GapCoordinateRecovery GapJointTargets GapNondyadic \
    GapLiftCompositeTargets GapLiftBetween GapLiftComposite GapLiftTypicalTargets GapLiftTypical \
    GapLiftWheelTargets GapLiftCharge GapLiftChargeRate GapLiftSeam GapLiftJoin GapLiftStitch \
    GapHighBits GapLiftWheel GapLiftReadTargets GapLiftRead \
    GapLiftFilterTargets GapLiftIndex GapLiftFilter GapLiftShift GapLiftFieldTargets GapLiftField \
    GapLiftSwitchTargets GapLiftDirection GapLiftScales GapLiftPairSwitchTargets \
    GapLiftAmplitude GapLiftResponse GapLiftSlots GapLiftPlace GapLiftReserve \
    GapLiftIndependent GapLiftSourceTargets GapLiftSource \
    GapBoxTargets GapBoxGrid GapBoxLattice GapBoxCoding GapBoxWidth GapBoxRate \
    GapBoxRoute GapBoxPlace GapBoxRectangle GapBoxCover GapBoxVolume \
    GapBoxReadingTargets GapBoxReading GapBoxFraction GapBoxRational \
    GapLatticeTargets GapLatticeUnit GapLatticePeel GapLatticeGrid \
    GapLatticeCoding GapLatticeWidth GapLatticeSchedule GapLatticePad \
    GapLatticeCharge GapLatticeOutput GapLatticeRectangle \
    GapChannelTargets GapChannelChoice GapChannelDiagonal GapChannelProfile \
    GapChannelPulse GapChannelResponse GapChannelFrame GapChannelPlacement \
    GapChannelDensity GapChannelGreedy GapChannelTrace GapChannelPattern \
    GapChannelControls \
    GapModTargets GapModSieve GapModRoom GapModWidth \
    GapModBase GapModSchedule GapModCharge GapModRate \
    GapModFill GapModInterval GapModWheelTargets GapModWheel \
    GapModCompress GapModShell GapModConverse GapModClusterTargets \
    GapModOrder GapModBlock GapModTail GapModLocal \
    GapModDyadicTargets GapModPrefix GapModGrid GapModDivisor GapModDyadic \
    GapGridTargets GapGridFlat GapGridSigned GapGridOrbit GapGridRational GapGridSharp \
    GapGridUnionTargets GapGridMinorant GapGridUnion GapGridQuietTargets \
    GapGridWindow GapGridSparse GapGridQuiet \
    GapGridRateTargets GapGridCost GapGridRate GapGridExactTargets GapGridExact \
    GapGridAlignedTargets GapGridCharge GapGridWidths GapGridAligned GapGridFailure \
    GapGridConsequenceTargets GapGridShare GapGridPower \
    PrimeTupleCleanup PrimeGapBrun LeastNonresidueSmallSieve LeastNonresidueProgression; do
  "$bin/lean" -DautoImplicit=false -o "$out/research/$m.olean" "research/$m.lean"
  "$bin/leanchecker" -v "research.$m"
done
cat > "$out/Check.lean" <<'LEAN'
import research.GapSpread
import research.GapMangoldt
import research.GapLogEquivalence
import research.GapMovingTail
import research.GapEntropyPhase
import research.GapBlockEntropy
import research.GapPacketCollision
import research.GapSignatureCompare
import research.GapRankLower
import research.GapRankFixed
import research.GapRankLocal
import research.GapWordTrim
import research.GapTrimCriterion
import research.GapInnovation
import research.GapWheelBudget
import research.GapShannonMoment
import research.GapUnfolded
import research.GapPairRate
import research.GapPairGrowing
import research.GapPairExtended
import research.GapLiftOffsets
import research.GapLiftConverse
import research.GapLiftSharp
import research.GapLiftTypical
import research.GapLiftWheel
import research.GapLiftRead
import research.GapLiftShift
import research.GapLiftField
import research.GapLiftSource
import research.GapBoxVolume
import research.GapBoxRational
import research.GapLatticeRectangle
import research.GapChannelControls
import research.GapModWheel
import research.GapModConverse
import research.GapModLocal
import research.GapModDyadic
import research.GapGridSharp
import research.GapGridQuiet
import research.GapGridRate
import research.GapGridExact
import research.GapGridPower
open RokickiConstant.GapCarry RokickiConstant.PrimeTupleSelberg
open RokickiConstant.GapModel
#print axioms MovingMod.allStarts
#print axioms MovingMod.translatesLaw_proof
#print axioms MovingMod.span_defect
#print axioms MovingMod.small_room
#print axioms MovingMod.width_budget
#print axioms MovingMod.Plan.strict
#print axioms MovingMod.Plan.rate
#print axioms MovingMod.Plan.fill
#print axioms MovingMod.powerLaw_proof
#print axioms MovingMod.benchmarkLaw_proof
#print axioms MovingMod.wheelLaw_proof
#print axioms MovingMod.compressed_error
#print axioms MovingMod.shell_words
#print axioms MovingMod.converseLaw_proof
#print axioms MovingMod.ordered_bound
#print axioms MovingMod.short_words
#print axioms MovingMod.local_tail
#print axioms MovingMod.free_prefix
#print axioms MovingMod.local_volume
#print axioms MovingMod.localLaw_proof
#print axioms MovingMod.finiteRateLaw_proof
#print axioms MovingMod.prefix_congr
#print axioms MovingMod.grid_prefix
#print axioms MovingMod.numerators_bound
#print axioms MovingMod.gridBoundLaw_proof
#print axioms MovingMod.common_divisor
#print axioms MovingMod.late_grid
#print axioms MovingMod.null_grid
#print axioms MovingMod.binaryGridLaw_proof
#print axioms MovingMod.flat_pair
#print axioms MovingMod.displacement
#print axioms MovingMod.shift_prefix
#print axioms MovingMod.constant_run
#print axioms MovingMod.signed_bound
#print axioms MovingMod.pair_cutoff
#print axioms MovingMod.orbit_window
#print axioms MovingMod.gridOrbitLaw_proof
#print axioms MovingMod.rational_step
#print axioms MovingMod.rationalGridLaw_proof
#print axioms MovingMod.prime_realizes
#print axioms MovingMod.rational_correction
#print axioms MovingMod.prime_stride
#print axioms MovingMod.patch_strict
#print axioms MovingMod.patch_tail
#print axioms MovingMod.patch_realizes
#print axioms MovingMod.one_mismatch
#print axioms MovingMod.sharpGridLaw_proof
#print axioms MovingMod.rational_difference_iff
#print axioms MovingMod.log_step
#print axioms MovingMod.level_step
#print axioms MovingMod.minorant_aligned
#print axioms MovingMod.minorant_le
#print axioms MovingMod.flexible_uniform
#print axioms MovingMod.aligned_flexible
#print axioms MovingMod.aligned_level
#print axioms MovingMod.family_null
#print axioms MovingMod.common_grid
#print axioms MovingMod.prime_mem_family
#print axioms MovingMod.familyLaw_proof
#print axioms MovingMod.mem_family_of_modulus
#print axioms MovingMod.tail_pos
#print axioms MovingMod.prefix_value
#print axioms MovingMod.finiteQuietLaw_proof
#print axioms MovingMod.quiet_of_thin
#print axioms MovingMod.thin_of_rate
#print axioms MovingMod.quiet_irrational
#print axioms MovingMod.quietLaw_proof
#print axioms MovingMod.rate_criterion
#print axioms MovingMod.shell_cover
#print axioms MovingMod.shellCostLaw_proof
#print axioms MovingMod.rate_of_cost
#print axioms MovingMod.individualRateLaw_proof
#print axioms MovingMod.belowRateLaw_proof
#print axioms MovingMod.wheel_exact
#print axioms MovingMod.exactIntervalLaw_proof
#print axioms MovingMod.recent_prefix
#print axioms MovingMod.window_bound
#print axioms MovingMod.windowChargeLaw_proof
#print axioms MovingMod.charge_rate
#print axioms MovingMod.tradeoffLaw_proof
#print axioms MovingMod.prefixRateLaw_proof
#print axioms MovingMod.failureRatioLaw_proof
#print axioms MovingMod.positiveShareLaw_proof
#print axioms MovingMod.wheelFailureLaw_proof
#print axioms MovingMod.no_failures
#print axioms MovingMod.power_interval
#print axioms MovingMod.powerExactLaw_proof
#print axioms liftBaseLaw_proof
#print axioms LiftPlan.local_sum
#print axioms LiftPlan.interval
#print axioms LiftPlan.edit_count
#print axioms lift_scale
#print axioms retries
#print axioms fastLiftLaw_proof
#print axioms offset_exceptions
#print axioms sparseOffsetsLaw_proof
#print axioms LiftCount.word_bound
#print axioms LiftCount.shell_words
#print axioms LiftCount.tail_bound
#print axioms LiftCount.prefixes
#print axioms LiftCount.volume_zero
#print axioms liftConverseLaw_proof
#print axioms plan_of_budget
#print axioms LiftPlan.rate_of_budget
#print axioms critical_budget
#print axioms critical_lower
#print axioms criticalLiftLaw_proof
#print axioms typicalLowerLaw_proof
#print axioms criticalRationalLaw_proof
#print axioms critical_plan
#print axioms frequent_between
#print axioms liftAlternative_proof
#print axioms prime_edit_bound
#print axioms LiftPlan.prime_change
#print axioms compositeLiftLaw_proof
#print axioms edit_split
#print axioms primeEdits_negligible
#print axioms LiftPlan.primeEdits_negligible
#print axioms typicalCompositeLaw_proof
#print axioms charge_count
#print axioms tiny_short
#print axioms chargedRateLaw_proof
#print axioms negligible_of_tiny
#print axioms LiftPlan.seam
#print axioms LiftStage.available
#print axioms wheel_exists
#print axioms LiftWheel.strict
#print axioms LiftWheel.tiny
#print axioms LiftWheel.block_structure
#print axioms LiftWheel.at_cut
#print axioms LiftWheel.interval
#print axioms LiftWheel.good
#print axioms wheelIntervalLaw_proof
#print axioms wheelRationalLaw_proof
#print axioms allReadingLaw_proof
#print axioms residueTransferLaw_proof
#print axioms letter_cast
#print axioms prime_letter
#print axioms filtered_primes
#print axioms filteredLaw_proof
#print axioms keptLaw_proof
#print axioms shiftExampleLaw_proof
#print axioms readingFieldLaw_proof
#print axioms Scales.first_derivative
#print axioms Scales.smaller
#print axioms scalesLaw_proof
#print axioms Switch.moved_sum
#print axioms Switch.moved_diff
#print axioms responseLaw_proof
#print axioms twin_space
#print axioms LiftWheel.slots
#print axioms LiftWheel.Slots.strict
#print axioms LiftWheel.Slots.edit_bound
#print axioms reserveLaw_proof
#print axioms independentIntervalLaw_proof
#print axioms independentRationalLaw_proof
#print axioms residueSources_countable
#print axioms sourceFieldLaw_proof
#print axioms separatedLaw_proof
#print axioms RokickiConstant.GapModel.Box.peel
#print axioms RokickiConstant.GapModel.Box.Plan.grid
#print axioms RokickiConstant.GapModel.Box.Plan.full_union
#print axioms RokickiConstant.GapModel.Box.codingLaw_proof
#print axioms RokickiConstant.GapModel.Box.width_lower
#print axioms RokickiConstant.GapModel.Box.rate
#print axioms RokickiConstant.GapModel.Box.Route.capacity
#print axioms RokickiConstant.GapModel.Box.Route.strict
#print axioms RokickiConstant.GapModel.Box.Route.realize
#print axioms RokickiConstant.GapModel.Box.Route.properties
#print axioms RokickiConstant.GapModel.Box.rectangleLaw_proof
#print axioms RokickiConstant.GapModel.Box.Cover.tail
#print axioms RokickiConstant.GapModel.Box.Cover.prefixes
#print axioms RokickiConstant.GapModel.Box.Cover.null
#print axioms RokickiConstant.GapModel.Box.volumeLaw_proof
#print axioms RokickiConstant.GapModel.Box.membershipLaw_proof
#print axioms RokickiConstant.GapModel.Box.familyLaw_proof
#print axioms RokickiConstant.GapModel.Box.contains_of_stable
#print axioms RokickiConstant.GapModel.Box.rat_choice
#print axioms RokickiConstant.GapModel.Box.changes
#print axioms RokickiConstant.GapModel.Box.composite
#print axioms RokickiConstant.GapModel.Box.rationalLaw_proof
#print axioms RokickiConstant.GapModel.Box.two_three
#print axioms RokickiConstant.GapModel.Box.Lattice.Bases.cop_g
#print axioms RokickiConstant.GapModel.Box.Lattice.peelLaw_proof
#print axioms RokickiConstant.GapModel.Box.Lattice.retry_controls
#print axioms RokickiConstant.GapModel.Box.Lattice.Scheme.grid
#print axioms RokickiConstant.GapModel.Box.Lattice.Scheme.rectangle
#print axioms RokickiConstant.GapModel.Box.Lattice.Bases.period_le
#print axioms RokickiConstant.GapModel.Box.Lattice.Schedule.capacity
#print axioms RokickiConstant.GapModel.Box.Lattice.Schedule.fresh
#print axioms RokickiConstant.GapModel.Box.Lattice.Schedule.strict
#print axioms RokickiConstant.GapModel.Box.Lattice.Schedule.count
#print axioms RokickiConstant.GapModel.Box.Lattice.Schedule.limit
#print axioms RokickiConstant.GapModel.Box.Lattice.Schedule.properties
#print axioms RokickiConstant.GapModel.Box.Lattice.Schedule.realize
#print axioms RokickiConstant.GapModel.Box.Lattice.distinctLaw_proof
#print axioms RokickiConstant.GapModel.Box.Lattice.distinctRationalLaw_proof
#print axioms RokickiConstant.GapModel.Box.Lattice.diagonal
#print axioms RokickiConstant.GapModel.Box.Lattice.controls
#print axioms RokickiConstant.GapModel.Channel.independent
#print axioms RokickiConstant.GapModel.Channel.choose_step
#print axioms RokickiConstant.GapModel.Channel.select
#print axioms RokickiConstant.GapModel.Channel.pattern_of_triangular
#print axioms RokickiConstant.GapModel.Channel.zero_earlier
#print axioms RokickiConstant.GapModel.Channel.positive
#print axioms RokickiConstant.GapModel.Channel.pulse_le
#print axioms RokickiConstant.GapModel.Channel.response_sum
#print axioms RokickiConstant.GapModel.Channel.one_row
#print axioms RokickiConstant.GapModel.Channel.Frame.grows
#print axioms RokickiConstant.GapModel.Channel.Frame.room
#print axioms RokickiConstant.GapModel.Channel.Frame.strict
#print axioms RokickiConstant.GapModel.Channel.Frame.stable
#print axioms RokickiConstant.GapModel.Channel.Frame.density
#print axioms RokickiConstant.GapModel.Channel.Frame.outputs
#print axioms RokickiConstant.GapModel.Channel.fill
#print axioms RokickiConstant.GapModel.Channel.Frame.ratio
#print axioms RokickiConstant.GapModel.Channel.Frame.sum_limit
#print axioms RokickiConstant.GapModel.Channel.Frame.triangular
#print axioms RokickiConstant.GapModel.Channel.Frame.interval
#print axioms RokickiConstant.GapModel.Channel.triangularLaw_proof
#print axioms RokickiConstant.GapModel.Channel.patternLaw_proof
#print axioms RokickiConstant.GapModel.Channel.exact_profile
#print axioms RokickiConstant.GapModel.Channel.all_rational
#print axioms RokickiConstant.GapModel.Channel.four_control
#print axioms spreadLaw_proof
#print axioms variationLaw_proof
#print axioms intensityLaw_proof
#print axioms weightMassLaw_proof
#print axioms intensityCriterion_proof
#print axioms uniformPairLaw_proof
#print axioms pairLossLaw_proof
#print axioms narrowBandLaw_proof
#print axioms gapDeviation_proof
#print axioms irrational_of_weighted_counts
#print axioms weightedCount_le
#print axioms adaptiveCriterion_proof
#print axioms uniformTripleLaw_proof
#print axioms tripleLossLaw_proof
#print axioms countMomentLaw_proof
#print axioms countMassLaw_proof
#print axioms factorialMomentLaw_proof
#print axioms smallTailLaw_proof
#print axioms logScaleLaw_proof
#print axioms logScaleEquivalence_proof
#print axioms movingTupleLaw_proof
#print axioms bad_anchor_bound
#print axioms thinPacketLaw_proof
#print axioms movingTailLaw_proof
#print axioms coverLaw_proof
#print axioms dimensionLaw_proof
#print axioms tailEntropyLaw_proof
#print axioms integerEntropyLaw_proof
#print axioms parityDigitLaw_proof
#print axioms phaseCapLaw_proof
#print axioms phaseCriterion_proof
#print axioms tailDecodeLaw_proof
#print axioms productCostLaw_proof
#print axioms blockEntropyLaw_proof
#print axioms phaseCollisionFinite_proof
#print axioms phaseCollisionGap_proof
#print axioms phaseCollisionCriterion_proof
#print axioms collisionPeriodLaw_proof
#print axioms collisionRefinement_proof
#print axioms movingCollisionCriterion_proof
#print axioms adaptivePhaseLaw_proof
#print axioms collision_edit
#print axioms roundedPacket_exact
#print axioms packet_disagreements
#print axioms packetTransferLaw_proof
#print axioms packetCollisionCriterion_proof
#print axioms pastLabelLaw_proof
#print axioms pastCollisionCriterion_proof
#print axioms pastRankGap_proof
#print axioms pastRankCriterion_proof
#print axioms past_collision_rank
#print axioms pastRank_of_collision
#print axioms shortRankCriterion_proof
#print axioms shortRankLower_proof
#print axioms rankCeiling_proof
#print axioms shortRankUpper_proof
#print axioms shortRankSum_attained
#print axioms shortRankExponent_proof
#print axioms shortRankLimsup_proof
#print axioms rankWordLaw_proof
#print axioms wheelWordLaw_proof
#print axioms wheelWordLimit_proof
#print axioms strideCriterion_proof
#print axioms taggedWordLaw_proof
#print axioms tagged_mass
#print axioms strideMomentCriterion_proof
#print axioms wheelWordUniform_proof
#print axioms consecutiveMomentLaw_proof
#print axioms localStrideLaw_proof
#print axioms wordSpreadLaw_proof
#print axioms rankPeriod_subpower
#print axioms wordTrimLaw_proof
#print axioms fixed_phase_rank
#print axioms rawStrideCriterion_proof
#print axioms rawTrimLaw_proof
#print axioms raw_le_tagged
#print axioms raw_of_trimmed
#print axioms trimmedStrideCriterion_proof
#print axioms geometric_fold
#print axioms raw_innovation_bound
#print axioms innovationCriterion_proof
#print axioms geometricPair_convolution
#print axioms wheelTiltLaw_proof
#print axioms modelMass_limit
#print axioms wheelModelLaw_proof
#print axioms posteriorLaw_proof
#print axioms modelLiftLaw_proof
#print axioms modelValue_inj
#print axioms modelValue_window
#print axioms posterior_model
#print axioms rationalWordCeiling_proof
#print axioms wordShannonCriterion_proof
#print axioms marginalShannonCriterion_proof
#print axioms shannonOfRaw_proof
#print axioms predictiveLaw_proof
#print axioms predictiveCriterion_proof
#print axioms pairWord_cost
#print axioms pairShannonCriterion_proof
#print axioms pair_word_lower
#print axioms halfPair_mean
#print axioms halfPair_rare
#print axioms pair_rank_gain
#print axioms pairRetainedLaw_proof
#print axioms pairOrderLaw_proof
#print axioms pairEntropySaving_proof
#print axioms pairRateLaw_proof
#print axioms packet_scales
#print axioms pair_lifts
#print axioms pairSmallSetLaw_proof
#print axioms entropy_of_scales
#print axioms pairAdditiveLaw_proof
#print axioms variable_tuple_bound
#print axioms variableDimensionLaw_proof
#print axioms difference_budget
#print axioms ordered_packet_count
#print axioms uniform_pair_sets
#print axioms pairUniformLoss_proof
#print axioms pairGrowingLaw_proof
#print axioms pairSequenceLaw_proof
#print axioms factorialMassLaw_proof
#print axioms differenceMassLaw_proof
#print axioms short_denominator
#print axioms shortTupleLaw_proof
#print axioms short_budget
#print axioms short_shell
#print axioms short_atom
#print axioms span_loss
#print axioms pairFiniteLaw_proof
#print axioms pairExtendedLaw_proof
#print axioms pairLongLaw_proof
#print axioms pair_half_upper
#print axioms pairPowerLaw_proof
#print axioms pairSubpowerLaw_proof
LEAN
"$bin/lean" "$out/Check.lean"
