module

-- The traversal below reads proof bodies, including private helpers.
-- A direct 'import all' is required for each module under Lean's module system.
-- The independent Challenge is deliberately excluded.
import all PCTSP
import all Solution
import all PCTSP.Accounting
import all PCTSP.ActiveJoinCoreV8
import all PCTSP.ActiveJoinInputV8
import all PCTSP.ActiveJoinStepV8
import all PCTSP.ActiveJoinV8
import all PCTSP.Assembly
import all PCTSP.AssemblyV6
import all PCTSP.Basic
import all PCTSP.CapacitiesV12
import all PCTSP.CapacityPolyhedronV12
import all PCTSP.CapacitySeparationV12
import all PCTSP.Closure
import all PCTSP.CompactDirectionV7
import all PCTSP.CompactLPMatrixV8
import all PCTSP.CompactLPNormalV8
import all PCTSP.CompactLPRootV8
import all PCTSP.CompactLPSolverV8
import all PCTSP.CompactMultiPortV11
import all PCTSP.CompactRootFlowV7
import all PCTSP.CompactTwinsV6
import all PCTSP.Construct
import all PCTSP.Contraction
import all PCTSP.CutParity
import all PCTSP.CutTreeV6
import all PCTSP.Depots
import all PCTSP.Detour
import all PCTSP.DiscountedStepsV6
import all PCTSP.Dist
import all PCTSP.EJBasic
import all PCTSP.EJExtreme
import all PCTSP.EJIntegral
import all PCTSP.EJMix
import all PCTSP.EJPerturb
import all PCTSP.EJTight
import all PCTSP.EdgeUniform
import all PCTSP.Edges
import all PCTSP.Eliminate
import all PCTSP.Entrances
import all PCTSP.EpigraphV6
import all PCTSP.ExactScanV6
import all PCTSP.Exchange
import all PCTSP.ExecutableAssemblyV8
import all PCTSP.ExecutableEulerV8
import all PCTSP.ExecutableGrowthV8
import all PCTSP.ExecutableLoopV6
import all PCTSP.ExecutablePruneV8
import all PCTSP.ExecutableRestoreV8
import all PCTSP.ExecutableSupplementV7
import all PCTSP.Extension
import all PCTSP.ExtensionLP
import all PCTSP.FamilySize
import all PCTSP.FinishScan
import all PCTSP.FinishScanV6
import all PCTSP.Finished
import all PCTSP.First
import all PCTSP.FirstPrice
import all PCTSP.FirstTrace
import all PCTSP.FractionalVertexV13
import all PCTSP.FrankTardosApproxV11
import all PCTSP.FrankTardosBasisV11
import all PCTSP.FrankTardosCoreV11
import all PCTSP.FrankTardosCountV12
import all PCTSP.FrankTardosDecodeV11
import all PCTSP.FrankTardosDirichletV11
import all PCTSP.FrankTardosFinderTimeV11
import all PCTSP.FrankTardosInterfaceV11
import all PCTSP.FrankTardosIntermediateV12
import all PCTSP.FrankTardosLLLV11
import all PCTSP.FrankTardosLoopV11
import all PCTSP.FrankTardosNativeTimeV11
import all PCTSP.FrankTardosWorkV12
import all PCTSP.FreeInteriorExampleV6
import all PCTSP.Grid
import all PCTSP.Growth
import all PCTSP.GrowthBits
import all PCTSP.GrowthBounds
import all PCTSP.GrowthCountV8
import all PCTSP.GrowthScanCountV8
import all PCTSP.GrowthV6
import all PCTSP.GrowthV8Prune
import all PCTSP.GrowthV8Trace
import all PCTSP.History
import all PCTSP.HistoryForestV6
import all PCTSP.IntegerThresholdBoundV12
import all PCTSP.IntegerThresholdV12
import all PCTSP.Interiors
import all PCTSP.Interpolation
import all PCTSP.JoinBoxV7
import all PCTSP.JoinPruneV7
import all PCTSP.JoinRayV7
import all PCTSP.JoinSolverV6
import all PCTSP.Joins
import all PCTSP.LPCertificateV6
import all PCTSP.Li
import all PCTSP.LiBaseV11
import all PCTSP.LiComparatorsV11
import all PCTSP.LiStrollV11
import all PCTSP.Lift
import all PCTSP.LowParity
import all PCTSP.MainAlgorithmV6
import all PCTSP.Matching
import all PCTSP.Merge
import all PCTSP.Model
import all PCTSP.MultiPortDecodeV11
import all PCTSP.MultiPortProject
import all PCTSP.MultiPortSizeV6
import all PCTSP.MultiPortV6
import all PCTSP.NativeAssemblyV8
import all PCTSP.NextEvent
import all PCTSP.Optimize
import all PCTSP.Optimum
import all PCTSP.Oracle
import all PCTSP.Ordered
import all PCTSP.OrderedRatesV6
import all PCTSP.OrderedV6
import all PCTSP.PaperV13
import all PCTSP.PartialParityV13
import all PCTSP.PointwiseAssemblyV7
import all PCTSP.PriceEqualityV6
import all PCTSP.Pricing
import all PCTSP.ProjectedAlgorithmV12
import all PCTSP.ProjectedBoxV12
import all PCTSP.ProjectedForestV13
import all PCTSP.ProjectedGradientV12
import all PCTSP.ProjectedLatticeV12
import all PCTSP.ProjectedLoopV12
import all PCTSP.ProjectedNearBoxV12
import all PCTSP.ProjectedOuterV12
import all PCTSP.ProjectedPhaseV12
import all PCTSP.ProjectedValueV13
import all PCTSP.Protected
import all PCTSP.Prune
import all PCTSP.Quota
import all PCTSP.QuotaCapacityV12
import all PCTSP.QuotaCompleteV6
import all PCTSP.QuotaCounterexample
import all PCTSP.QuotaCounterexampleGeneralV11
import all PCTSP.QuotaDirection
import all PCTSP.QuotaIntegerThresholdV12
import all PCTSP.Rates
import all PCTSP.RationalEllipsoidContainmentV12
import all PCTSP.RationalEllipsoidCoreV12
import all PCTSP.RationalEllipsoidDetV12
import all PCTSP.RationalEllipsoidDirectionV12
import all PCTSP.RationalEllipsoidInitialV12
import all PCTSP.RationalEllipsoidLoopV12
import all PCTSP.RealDiscountedV6
import all PCTSP.RealLP
import all PCTSP.RealLi
import all PCTSP.RealMixed
import all PCTSP.RealPricesV6
import all PCTSP.RealQuotaV6
import all PCTSP.RealResult
import all PCTSP.Recover
import all PCTSP.RecoverPrice
import all PCTSP.ReferenceDirectionV6
import all PCTSP.Result
import all PCTSP.ReverseTransferV10
import all PCTSP.RootFlowMaxV7
import all PCTSP.Route
import all PCTSP.RoutingBasicV13
import all PCTSP.RoutingChoiceV13
import all PCTSP.RoutingClusterV13
import all PCTSP.RoutingCompactV13
import all PCTSP.RoutingConnectionV13
import all PCTSP.RoutingContactV13
import all PCTSP.RoutingCoverV13
import all PCTSP.RoutingFirstV13
import all PCTSP.RoutingGenerateV13
import all PCTSP.RoutingImproveV13
import all PCTSP.RoutingIterateV13
import all PCTSP.RoutingLayersV13
import all PCTSP.RoutingLeafV13
import all PCTSP.RoutingListsV13
import all PCTSP.RoutingMainV13
import all PCTSP.RoutingMaskV13
import all PCTSP.RoutingMultiV13
import all PCTSP.RoutingParametersV13
import all PCTSP.RoutingPatternTapeV13
import all PCTSP.RoutingPatternV13
import all PCTSP.RoutingPermuteV13
import all PCTSP.RoutingPhiTimeV13
import all PCTSP.RoutingPhiV13
import all PCTSP.RoutingPlansV13
import all PCTSP.RoutingPrefixV13
import all PCTSP.RoutingProgramV13
import all PCTSP.RoutingRefineV13
import all PCTSP.RoutingRemoveV13
import all PCTSP.RoutingRootV13
import all PCTSP.RoutingRowsV13
import all PCTSP.RoutingSavingsV13
import all PCTSP.RoutingScanV13
import all PCTSP.RoutingSelectV13
import all PCTSP.RoutingSeparateV13
import all PCTSP.RoutingSizeV13
import all PCTSP.RoutingSmallV13
import all PCTSP.RoutingStarV13
import all PCTSP.RoutingTableV13
import all PCTSP.RoutingTapeV13
import all PCTSP.RoutingTracksV13
import all PCTSP.RoutingUpdateV13
import all PCTSP.RoutingWeaveV13
import all PCTSP.Run
import all PCTSP.RuntimeActiveDataV8
import all PCTSP.RuntimeArithmeticV9
import all PCTSP.RuntimeBoundedMachineV12
import all PCTSP.RuntimeCodecWorkV12
import all PCTSP.RuntimeCompactJoinV8
import all PCTSP.RuntimeCompactTapeBridgeV9
import all PCTSP.RuntimeCompactTapeCorrectV9
import all PCTSP.RuntimeCompactTapeSpecV8
import all PCTSP.RuntimeCompactTapeTermV9
import all PCTSP.RuntimeCompactTapeV8
import all PCTSP.RuntimeCopiesBridgeV9
import all PCTSP.RuntimeCopiesParityV9
import all PCTSP.RuntimeCopiesV9
import all PCTSP.RuntimeCopiesV9Defs
import all PCTSP.RuntimeCountedApproxV12
import all PCTSP.RuntimeDirectionLoopV9
import all PCTSP.RuntimeDirectionSpecV9
import all PCTSP.RuntimeDirectionV9
import all PCTSP.RuntimeDiscountedDirectionV10
import all PCTSP.RuntimeDiscountedOptimizeV10
import all PCTSP.RuntimeDiscountedOracleBoundsV10
import all PCTSP.RuntimeDiscountedRoundV10
import all PCTSP.RuntimeDiscountedRowsSpecV10
import all PCTSP.RuntimeDiscountedRowsV10
import all PCTSP.RuntimeDiscountedSeparatorSpecV10
import all PCTSP.RuntimeDiscountedSeparatorV10
import all PCTSP.RuntimeDiscountedStandaloneV10
import all PCTSP.RuntimeEdgePaddingV11
import all PCTSP.RuntimeEulerBridgeV8
import all PCTSP.RuntimeEulerV8
import all PCTSP.RuntimeFinalBoundV9
import all PCTSP.RuntimeFinalCountedV12
import all PCTSP.RuntimeFinalDecodedWorkV12
import all PCTSP.RuntimeFinalSpecV9
import all PCTSP.RuntimeFinalV9
import all PCTSP.RuntimeGraphBitsV9
import all PCTSP.RuntimeGraphOpsSpecV9
import all PCTSP.RuntimeGraphOpsV9
import all PCTSP.RuntimeGrowthSelectionV9
import all PCTSP.RuntimeGrowthTapeDefsV9
import all PCTSP.RuntimeGrowthTapeEventSpecV9
import all PCTSP.RuntimeGrowthTapeGuardV9
import all PCTSP.RuntimeGrowthTapeInitialV9
import all PCTSP.RuntimeGrowthTapeLoopSpecV9
import all PCTSP.RuntimeGrowthTapePrefixInitV9
import all PCTSP.RuntimeGrowthTapePrefixV9
import all PCTSP.RuntimeGrowthTapeRateSpecV9
import all PCTSP.RuntimeGrowthTapeShapeV9
import all PCTSP.RuntimeGrowthTapeSizeV9
import all PCTSP.RuntimeGrowthTapeSpecV9
import all PCTSP.RuntimeGrowthTapeTransitionV9
import all PCTSP.RuntimeGrowthTapeV9
import all PCTSP.RuntimeGrowthV8
import all PCTSP.RuntimeHalfMarginV12
import all PCTSP.RuntimeInputV9
import all PCTSP.RuntimeInterpolationV9
import all PCTSP.RuntimeJoinInputSpecV8
import all PCTSP.RuntimeJoinInputV8
import all PCTSP.RuntimeJoinTheoremV8
import all PCTSP.RuntimeJoinV8
import all PCTSP.RuntimeKernelBridgeV8
import all PCTSP.RuntimeKernelV8
import all PCTSP.RuntimeLPCompileV8
import all PCTSP.RuntimeLPFreeCompleteV10
import all PCTSP.RuntimeLPFreeCountedBoundV12
import all PCTSP.RuntimeLPFreeCountedV12
import all PCTSP.RuntimeLPFreeObjectiveV10
import all PCTSP.RuntimeLPFreeReferenceV10
import all PCTSP.RuntimeLPFreeSpecV10
import all PCTSP.RuntimeLPFreeStrictV10
import all PCTSP.RuntimeLPFreeTightnessV10
import all PCTSP.RuntimeLPFreeV10
import all PCTSP.RuntimeLPGraphAutoV8
import all PCTSP.RuntimeLPGraphSpecV8
import all PCTSP.RuntimeLPGraphV8
import all PCTSP.RuntimeLPV8
import all PCTSP.RuntimeLiBaseV11
import all PCTSP.RuntimeLiRouteV11
import all PCTSP.RuntimeLiStrollV11
import all PCTSP.RuntimeMainFeasibilityV11
import all PCTSP.RuntimeMainHalfMarginV12
import all PCTSP.RuntimeMainNativeV12
import all PCTSP.RuntimeMainOracleV10
import all PCTSP.RuntimeMetricInputCompressV10
import all PCTSP.RuntimeMetricInputCoreV10
import all PCTSP.RuntimeMetricInputSpecV10
import all PCTSP.RuntimeMetricMatrixV11
import all PCTSP.RuntimeMetricOutputAdapterV10
import all PCTSP.RuntimeMetricOutputCompleteV10
import all PCTSP.RuntimeMetricOutputOracleV10
import all PCTSP.RuntimeMetricOutputSpecV10
import all PCTSP.RuntimeMetricOutputV10
import all PCTSP.RuntimeMetricShortcutV11
import all PCTSP.RuntimeMetricTourV9
import all PCTSP.RuntimeMixedCompleteV10
import all PCTSP.RuntimeMixedCorrectV10
import all PCTSP.RuntimeMixedDecodeSpecV10
import all PCTSP.RuntimeMixedDecodeV10
import all PCTSP.RuntimeMixedInputV10
import all PCTSP.RuntimeMixedLabelsV10
import all PCTSP.RuntimeMixedLiftV10
import all PCTSP.RuntimeMultiPortCapV11
import all PCTSP.RuntimeMultiPortCorrectV12
import all PCTSP.RuntimeMultiPortGraphV12
import all PCTSP.RuntimeMultiPortJoinV12
import all PCTSP.RuntimeMultiPortLabelsV11
import all PCTSP.RuntimeMultiPortParityV12
import all PCTSP.RuntimeMultiPortTapeSpecV11
import all PCTSP.RuntimeMultiPortTapeV11
import all PCTSP.RuntimeMultiPortTerminalV12
import all PCTSP.RuntimeNativeCountedV12
import all PCTSP.RuntimeOddCutAdapterV8
import all PCTSP.RuntimeOddCutSpecV8
import all PCTSP.RuntimeOddCutV8
import all PCTSP.RuntimeOracleEpigraphV11
import all PCTSP.RuntimeOracleLPV10
import all PCTSP.RuntimeOracleLatticeV11
import all PCTSP.RuntimeOraclePolyhedronV11
import all PCTSP.RuntimeOracleSmallDualV11
import all PCTSP.RuntimeOrderedV10
import all PCTSP.RuntimeOrdinaryV13
import all PCTSP.RuntimePartialParityV13
import all PCTSP.RuntimePipelineComparatorV9
import all PCTSP.RuntimePipelineCorrectV9
import all PCTSP.RuntimePipelineSpecV9
import all PCTSP.RuntimePipelineTimeV9
import all PCTSP.RuntimePipelineV9
import all PCTSP.RuntimePreprocessCorrectV9
import all PCTSP.RuntimePreprocessInputSpecV9
import all PCTSP.RuntimePreprocessScanV9
import all PCTSP.RuntimePreprocessSpecV9
import all PCTSP.RuntimePreprocessTimeV9
import all PCTSP.RuntimePreprocessV9
import all PCTSP.RuntimeProjectedCorrectV13
import all PCTSP.RuntimeProjectedDecodeSpecV13
import all PCTSP.RuntimeProjectedDecodeV13
import all PCTSP.RuntimeProjectedLoopSpecV13
import all PCTSP.RuntimeProjectedLoopV13
import all PCTSP.RuntimeProjectedMainV13
import all PCTSP.RuntimeProjectedSizeV13
import all PCTSP.RuntimeProjectedStepSpecV13
import all PCTSP.RuntimeProjectedStepV13
import all PCTSP.RuntimePruneSpecV8
import all PCTSP.RuntimePruneV8
import all PCTSP.RuntimeQuotaCompleteV11
import all PCTSP.RuntimeQuotaDirectionV11
import all PCTSP.RuntimeQuotaHalfMarginV12
import all PCTSP.RuntimeQuotaLatticeV11
import all PCTSP.RuntimeQuotaLoopV11
import all PCTSP.RuntimeQuotaNativeV12
import all PCTSP.RuntimeQuotaOptimizeV10
import all PCTSP.RuntimeQuotaOracleBoundsV10
import all PCTSP.RuntimeQuotaRestoreV11
import all PCTSP.RuntimeQuotaSeparatorV10
import all PCTSP.RuntimeQuotaThresholdNativeV12
import all PCTSP.RuntimeQuotaThresholdSeparatorV12
import all PCTSP.RuntimeQuotaThresholdValidityV12
import all PCTSP.RuntimeRationalFeasCorrectV12
import all PCTSP.RuntimeRationalFeasDecodeV12
import all PCTSP.RuntimeRationalFeasDirectionV12
import all PCTSP.RuntimeRationalFeasFuelV12
import all PCTSP.RuntimeRationalFeasGrowthV12
import all PCTSP.RuntimeRationalFeasLoopV12
import all PCTSP.RuntimeRationalFeasStepV12
import all PCTSP.RuntimeRationalFeasZeroV12
import all PCTSP.RuntimeRayBridgeV8
import all PCTSP.RuntimeRayV8
import all PCTSP.RuntimeReachV9
import all PCTSP.RuntimeRescanV9
import all PCTSP.RuntimeRestorePruneV9
import all PCTSP.RuntimeRestoreSpecV9
import all PCTSP.RuntimeRestoreV9
import all PCTSP.RuntimeRootPruneBridgeV9
import all PCTSP.RuntimeRootPruneSpecV9
import all PCTSP.RuntimeScanAttachV9
import all PCTSP.RuntimeScanBridgeV9
import all PCTSP.RuntimeScanHistoryDefsV9
import all PCTSP.RuntimeScanHistoryV9
import all PCTSP.RuntimeScanV9
import all PCTSP.RuntimeStandaloneFeasibilityV11
import all PCTSP.RuntimeStrictBudgetV9
import all PCTSP.RuntimeStrictCompleteV9
import all PCTSP.RuntimeStrictKKOV9
import all PCTSP.RuntimeStrictSelectV9
import all PCTSP.RuntimeStrictSpecV9
import all PCTSP.RuntimeStrongCompleteV10
import all PCTSP.RuntimeStrongCountedBoundV12
import all PCTSP.RuntimeStrongCountedSolverV12
import all PCTSP.RuntimeStrongFTV11
import all PCTSP.RuntimeStrongGrowthCountV10
import all PCTSP.RuntimeStrongGrowthV10
import all PCTSP.RuntimeStrongNativeV11
import all PCTSP.RuntimeStrongPreprocessV10
import all PCTSP.RuntimeStrongScanV10
import all PCTSP.RuntimeStrongV10
import all PCTSP.RuntimeSubtourEndpointsV11
import all PCTSP.RuntimeSubtourLPV11
import all PCTSP.RuntimeSubtourMathV11
import all PCTSP.RuntimeSubtourRealV11
import all PCTSP.RuntimeSubtourRoundV11
import all PCTSP.RuntimeSubtourTreeV11
import all PCTSP.RuntimeSupplementBridgeV9
import all PCTSP.RuntimeSupplementHistoryV9
import all PCTSP.RuntimeSupplementV9
import all PCTSP.RuntimeSupplementV9Defs
import all PCTSP.RuntimeThresholdNativeV12
import all PCTSP.RuntimeThresholdSeparatorV12
import all PCTSP.RuntimeThresholdV9
import all PCTSP.RuntimeThresholdValidityV12
import all PCTSP.RuntimeTwoTerminalCoreV11
import all PCTSP.RuntimeTwoTerminalDiscountV11
import all PCTSP.RuntimeV6
import all PCTSP.RuntimeWalkNativeV8
import all PCTSP.RuntimeWalkSpecV8
import all PCTSP.RuntimeWalkV8
import all PCTSP.RuntimeZeroForestSpecV10
import all PCTSP.RuntimeZeroForestV10
import all PCTSP.Scan
import all PCTSP.Second
import all PCTSP.SecondScan
import all PCTSP.Sharp
import all PCTSP.Slack
import all PCTSP.SparseGrowthV6
import all PCTSP.Speeds
import all PCTSP.Split
import all PCTSP.Stages
import all PCTSP.Statement
import all PCTSP.StatementV6
import all PCTSP.Strict
import all PCTSP.StrictAssemblyV6
import all PCTSP.Switch
import all PCTSP.Terminals
import all PCTSP.Threshold
import all PCTSP.TieBreakingV12
import all PCTSP.Tightness
import all PCTSP.Trails
import all PCTSP.Transfer
import all PCTSP.TransferV6
import all PCTSP.TwinBasic
import all PCTSP.TwinForward
import all PCTSP.TwinRound
import all PCTSP.TwinStep
import all PCTSP.Twins
import all PCTSP.TwoBudgets
import all PCTSP.TwoTerminalDiscountV11
import all PCTSP.UniformResult
import all PCTSP.UniqueRootV6
import all PCTSP.Walk
import all PCTSP.WeightOrder
import all PCTSP.WeightReductionV6
import all Uniform.Frontier.Alternative
import all Uniform.Frontier.AlternativeMargin
import all Uniform.Frontier.AlternativeMatrix
import all Uniform.Frontier.Apex
import all Uniform.Frontier.ApexTime
import all Uniform.Frontier.Arms
import all Uniform.Frontier.Bonus
import all Uniform.Frontier.Breaks
import all Uniform.Frontier.BreaksTime
import all Uniform.Frontier.Bridge
import all Uniform.Frontier.Checked
import all Uniform.Frontier.ChoiceSpec
import all Uniform.Frontier.Codec
import all Uniform.Frontier.CompileLP
import all Uniform.Frontier.Compress
import all Uniform.Frontier.CounterTime
import all Uniform.Frontier.Counters
import all Uniform.Frontier.Cuts
import all Uniform.Frontier.DecisionBudget
import all Uniform.Frontier.DecisionInput
import all Uniform.Frontier.DecodeTime
import all Uniform.Frontier.EncodeTime
import all Uniform.Frontier.FeasibleSpec
import all Uniform.Frontier.First
import all Uniform.Frontier.Flood
import all Uniform.Frontier.FloodTime
import all Uniform.Frontier.FlowCodec
import all Uniform.Frontier.FlowProgram
import all Uniform.Frontier.FlowSearchTime
import all Uniform.Frontier.FlowSimulation
import all Uniform.Frontier.FlowSpec
import all Uniform.Frontier.FlowTime
import all Uniform.Frontier.FromTable
import all Uniform.Frontier.Grid
import all Uniform.Frontier.HomCore
import all Uniform.Frontier.HomDecision
import all Uniform.Frontier.HomDecisionMath
import all Uniform.Frontier.HomDecisionMatrix
import all Uniform.Frontier.HomPrune
import all Uniform.Frontier.HomPruneMath
import all Uniform.Frontier.HomPruneSpec
import all Uniform.Frontier.HomRecoveryLinear
import all Uniform.Frontier.HomRecoveryMath
import all Uniform.Frontier.HomSolve
import all Uniform.Frontier.Incidence
import all Uniform.Frontier.Inner
import all Uniform.Frontier.InnerSpec
import all Uniform.Frontier.InnerTime
import all Uniform.Frontier.InputGrid
import all Uniform.Frontier.Interface
import all Uniform.Frontier.Keep
import all Uniform.Frontier.KeepTime
import all Uniform.Frontier.LPMatrix
import all Uniform.Frontier.LPOrder
import all Uniform.Frontier.LPTime
import all Uniform.Frontier.Layout
import all Uniform.Frontier.LayoutTime
import all Uniform.Frontier.LinearField
import all Uniform.Frontier.Masks
import all Uniform.Frontier.Materialize
import all Uniform.Frontier.NumericSpec
import all Uniform.Frontier.Outer
import all Uniform.Frontier.OuterLoop
import all Uniform.Frontier.OuterScale
import all Uniform.Frontier.OuterTime
import all Uniform.Frontier.Output
import all Uniform.Frontier.Parse
import all Uniform.Frontier.PathSpec
import all Uniform.Frontier.PieceBound
import all Uniform.Frontier.PieceOrder
import all Uniform.Frontier.Pivot
import all Uniform.Frontier.Prepare
import all Uniform.Frontier.Project
import all Uniform.Frontier.ProjectLaw
import all Uniform.Frontier.ProjectTime
import all Uniform.Frontier.Projection
import all Uniform.Frontier.ProjectionTime
import all Uniform.Frontier.Prune
import all Uniform.Frontier.PruneTime
import all Uniform.Frontier.Rank
import all Uniform.Frontier.RealDecompKernel
import all Uniform.Frontier.Reconstruct
import all Uniform.Frontier.Records
import all Uniform.Frontier.Release
import all Uniform.Frontier.RescaleCore
import all Uniform.Frontier.RescaleSpec
import all Uniform.Frontier.RootSpec
import all Uniform.Frontier.Rooting
import all Uniform.Frontier.Rounding
import all Uniform.Frontier.ScheduleNumbers
import all Uniform.Frontier.ScheduleTime
import all Uniform.Frontier.Segments
import all Uniform.Frontier.Serialize
import all Uniform.Frontier.Stages
import all Uniform.Frontier.StagesTime
import all Uniform.Frontier.Stream
import all Uniform.Frontier.System
import all Uniform.Frontier.TCutActionTime
import all Uniform.Frontier.TCutAnswer
import all Uniform.Frontier.TCutCore
import all Uniform.Frontier.TCutMask
import all Uniform.Frontier.TCutProgram
import all Uniform.Frontier.TCutProof
import all Uniform.Frontier.TCutRun
import all Uniform.Frontier.TCutTime
import all Uniform.Frontier.TableSpec
import all Uniform.Frontier.Transducer
import all Uniform.Frontier.TrimSpec
import all Uniform.Frontier.View
public meta import Lean.Util.CollectAxioms
public meta import Lean.Util.FoldConsts

meta section

open Lean

-- Traverse actual project proof bodies, independently of the axiom cache.
partial def projectDeps (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  let some i := env.getModuleIdxFor? n | return
  if env.header.moduleNames[i]! != `Solution && !(`PCTSP).isPrefixOf env.header.moduleNames[i]! then return
  modify (·.insert n)
  let some ci := env.find? n | return
  for c in ci.getUsedConstantsAsSet do
    projectDeps env c

def deps (env : Environment) (n : Name) : NameSet := ((projectDeps env n).run {}).2

/- Examine every safe declaration originating in a project module, including
private declarations, by following the kernel's transitive dependencies. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut theorems : Nat := 0
  for (n,ci) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx]!
    if (mod == `Solution || (`PCTSP).isPrefixOf mod || (`Uniform).isPrefixOf mod) && !ci.isUnsafe && !ci.isPartial then
      names := names.push n
      if let .thmInfo _ := ci then
        theorems := theorems + 1
  if names.isEmpty then throwError "No project declarations found"
  if env.header.moduleNames.contains `Challenge then throwError "Challenge imported in solution"
  if !env.header.moduleNames.contains `Solution then throwError "Missing Solution"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut found : NameSet := {}
  for n in names do
    let axs ← collectAxioms n
    for ax in axs do
      if !allowed.contains ax then
        throwError "Unexpected axiom: {ax} in {n}"
      found := found.insert ax
  logInfo m!"Checked {names.size} declarations ({theorems} theorem declarations); axioms {found.toArray}"

#print axioms PCTSP.Statement.three_halves
#print axioms PCTSP.Statement.walk_point
#print axioms PCTSP.Growth.Next.full
#print axioms PCTSP.Matching.match_separation
#print axioms PCTSP.Li.common_real_optimum
#print axioms PCTSP.Edges.real_mixed_gap
#print axioms PCTSP.Model.strict_real
#print axioms PCTSP.Model.pctsp
#print axioms PCTSP.Model.pctsp_real
#print axioms PCTSP.Model.pctsp_integral
#print axioms PCTSP.Model.domination
#print axioms PCTSP.Recovery.price_recovery
#print axioms PCTSP.Model.strict_pctsp
#print axioms PCTSP.Model.at_kko
#print axioms PCTSP.Model.mixed_gap
#check PCTSP.Model.pctsp_real
#check PCTSP.Model.strict_pctsp
#check PCTSP.Statement.three_halves
#check PCTSP.Model.MetricRounding

#print axioms PCTSP.TwinStep.forest_rounding
#print axioms PCTSP.Interpolation.denominator

#check PCTSP.TwoBudgets.strict_real
#check PCTSP.TwoBudgets.mixed_gap
#check PCTSP.TwinStep.forest_rounding

-- Additional manuscript-v6 interfaces and bounds.
#print axioms PCTSP.GrowthV6.supplement
#print axioms PCTSP.GrowthV6.parity_bound
#print axioms PCTSP.TransferV6.metric_from_all_city
#print axioms PCTSP.TransferV6.strict_expanded
#print axioms PCTSP.Ordered.ordered_transfer_v6
#print axioms PCTSP.Quota.rounding_general
#print axioms PCTSP.Quota.denominator
#print axioms PCTSP.Contraction.general_lift_blocks

#print axioms PCTSP.Model.pctsp_real_v6
#print axioms PCTSP.DiscountedV6.exact_rounding
#print axioms PCTSP.DiscountedV6.real_rounding_complete
#print axioms PCTSP.CutTreeV6.Certificate.no_violations_iff
#print axioms PCTSP.EpigraphV6.Optimal.round
#print axioms PCTSP.JoinSolverV6.minimize_uniform
#print axioms PCTSP.Growth.Next.ordered_full
#print axioms PCTSP.Interpolation.rounding_bit_trace
#print axioms PCTSP.WeightReduction.best_iff
#print axioms PCTSP.QuotaCounterexample.no_rounding

#print axioms PCTSP.Statement.three_halves_v6
#print axioms PCTSP.Model.pctsp_real_epigraph_v6
#print axioms PCTSP.Model.complete_from_tree_with_solver_v6
#print axioms PCTSP.Model.complete_from_tree_epigraph_v6
#print axioms PCTSP.Growth.Finished.first_v6
#print axioms PCTSP.Growth.Finished.scan_v6
#print axioms PCTSP.Scan.History.one_root
#print axioms PCTSP.DiscountedV6.real_price_saddle
#print axioms PCTSP.DiscountedV6.price_slack_real
#print axioms PCTSP.EpigraphV6.optimum_of_polyhedron
#print axioms PCTSP.Quota.rounding_even
#print axioms PCTSP.MultiPortV6.capped
#print axioms PCTSP.Quota.energy_clamp
#print axioms PCTSP.CompactTwins.compact_size
#print axioms PCTSP.CompactTwins.capped_fractional
#print axioms PCTSP.Growth.Next.sparse_full_bits
#print axioms PCTSP.ExecutableLoopV6.solve_spec
#print axioms PCTSP.ReferenceDirectionV6.solve_optimal

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for result in #[``PCTSP.Statement.three_halves_v6, ``PCTSP.TransferV6.strict_expanded] do
    let state := deps env result
    for needed in #[``PCTSP.GrowthV6.supplement, ``PCTSP.GrowthV6.parity_bound,
        ``PCTSP.Growth.Finished.first_v6, ``PCTSP.Growth.Finished.scan_v6,
        ``PCTSP.Scan.History.one_root, ``PCTSP.EpigraphV6.optimum_of_polyhedron,
        ``PCTSP.DiscountedV6.exact_rounding, ``PCTSP.Twins.capped] do
      if !state.contains needed then
        throwError "Missing v6 dependency: {needed} in {result}"
    logInfo m!"{result}: v6 scan, accounting, epigraph and interpolation verified"
  let state := deps env ``PCTSP.Quota.rounding_even
  for needed in #[``PCTSP.MultiPortV6.capped,``PCTSP.MultiPortV6.feasible,
      ``PCTSP.MultiPortV6.one,``PCTSP.Quota.round,``PCTSP.Contraction.general_lift_blocks] do
    if !state.contains needed then
      throwError "Missing quota dependency: {needed}"
  logInfo "Variable-quota gadget, lifting and interpolation verified"
#print axioms PCTSP.RealQuotaV6.real_rounding_complete
#print axioms PCTSP.DiscountedV6.fractional_price_equality

#print axioms PCTSP.FreeInteriorExampleV6.tight
#print axioms PCTSP.FreeInteriorExampleV6.fractional_witness

#print axioms PCTSP.CompactRootFlowV7.matrix_iff
#print axioms PCTSP.CompactRootFlowV7.variable_count
#print axioms PCTSP.CompactRootFlowV7.row_count
#print axioms PCTSP.CompactRootFlowV7.rationalFlowExists_proved
#print axioms PCTSP.CompactRootFlowV7.optimal_transfer_real_proved
#print axioms PCTSP.ExecutableSupplementV7.supplementFromHistory_spec
#print axioms PCTSP.Model.PointwiseV7.complete_from_rescans_with_solver
#print axioms PCTSP.Model.PointwiseV7.strict_from_rescans_with_solver
#print axioms PCTSP.CompactDirections.pickDirection_spec
#print axioms PCTSP.JoinBoxV7.integral_of_unique_tight
#print axioms PCTSP.JoinRayV7.all_rows_after_snap
#print axioms PCTSP.JoinRayV7.denominator_bound
#print axioms PCTSP.JoinPrune.scan_join

-- Native v8 components and algorithm-level correctness.
#print axioms PCTSP.RuntimeJoinInput.polynomial_join
#print axioms PCTSP.RuntimeJoinInput.join_time
#print axioms PCTSP.RuntimeJoinInput.join_spec
#print axioms PCTSP.RuntimeWalkSpec.native_matches
#print axioms PCTSP.CompactLPSolverV8.GraphTape.solveGraphPrimal_time
#print axioms PCTSP.CompactLPSolverV8.GraphTape.solveGraphPrimal_spec
#print axioms PCTSP.NativeAssemblyV8.nativeRun_spec
#print axioms PCTSP.NativeAssemblyV8.nativeStrict_from_metric
#print axioms PCTSP.RuntimeEuler.decode_time
#print axioms PCTSP.RuntimeEuler.decodePCTSP_time
#print axioms PCTSP.RuntimeEuler.decodePCTSP_spec
#print axioms PCTSP.NativeAssemblyV8.nativeRun_walkComparator
#print axioms PCTSP.RuntimeCompactTape.solve_time

-- End-to-end native v9 certification: check the dependency closure of
-- the theorem whose conclusion asserts BOTH runtime and correctness.
#print axioms PCTSP.RuntimePipeline.uniform_three_halves
#print axioms PCTSP.RuntimePipeline.run_spec
#print axioms PCTSP.RuntimePipeline.run_time
#print axioms PCTSP.RuntimeStrictBudget.uniform_strict
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let result := ``PCTSP.RuntimePipeline.uniform_three_halves
  let state := deps env result
  for needed in #[``PCTSP.RuntimePipeline.run_spec,
      ``PCTSP.RuntimePipeline.run_time,
      ``PCTSP.RuntimeInputV9.solveLP_time, ``PCTSP.RuntimeInputV9.solveLP_spec,
      ``PCTSP.RuntimeGrowthTape.full_time, ``PCTSP.RuntimeGrowthTape.full_refine,
      ``PCTSP.RuntimeSupplement.supplement_time, ``PCTSP.RuntimeSupplement.valid_history,
      ``PCTSP.RuntimeDirection.pick_time, ``PCTSP.RuntimeDirection.pick_spec,
      ``PCTSP.RuntimeInterpolation.solve_time, ``PCTSP.RuntimeInterpolation.solve_spec,
      ``PCTSP.RuntimeFinal.finish_time, ``PCTSP.RuntimeFinal.finish_correct,
      ``PCTSP.RuntimeScan.scan_history] do
    if !state.contains needed then
      throwError "Missing native dependency: {needed} in {result}"
  logInfo "v9 uniform theorem uses the actual LP, growth, supplement, direction, interpolation, scan and route certificates."
  let state := deps env ``PCTSP.RuntimeStrictBudget.uniform_strict
  for needed in #[``PCTSP.RuntimeStrictBudget.first_branch_spec,
      ``PCTSP.RuntimeStrictBudget.metric_branch_spec,
      ``PCTSP.RuntimeStrictBudget.choose_route_spec,
      ``PCTSP.RuntimeStrictBudget.runWithMetric_time] do
    if !state.contains needed then throwError "Missing strict-transfer dependency: {needed}"
  logInfo "v9 conditional strict theorem uses actual first branch, metric input contract, cost selection, and machine time."
#print axioms PCTSP.RuntimeStrictBudget.uniform_strict_at_kko
#print axioms PCTSP.RuntimeMetricTour.run_simple

-- v10 manuscript algorithm, independent fractional rounding, exact
-- implicit epigraph oracle, strict metric adapters, mixed decoding.
#print axioms PCTSP.RuntimeDiscountedRound.uniform_rounding
#print axioms PCTSP.RuntimeDiscountedSeparator.separateLinear_spec
#print axioms PCTSP.RuntimeDiscountedOptimize.exists_solver_from_oracle
#print axioms PCTSP.RuntimeDiscountedOptimize.runStandalone_spec
#print axioms PCTSP.RuntimeLPFree.Reference.run_reference_spec
#print axioms PCTSP.RuntimeLPFree.run_exact_objective
#print axioms PCTSP.RuntimeMainOracle.exact_three_halves
#print axioms PCTSP.RuntimeMainOracle.exact_strict_at_kko
#print axioms PCTSP.RuntimeMainOracle.exact_mixed_at_kko
#print axioms PCTSP.RuntimeMainOracle.compressed_three_halves
#print axioms PCTSP.RuntimeMetricOutput.uniform_strict_at_kko_from_ordinary
#print axioms PCTSP.RuntimeMixed.uniform_plus
#print axioms PCTSP.RuntimeStrong.compressed_tape_bound
#print axioms PCTSP.RuntimeGrowthTape.Counted.fullW_spec
#print axioms PCTSP.RuntimePreprocess.Counted.prepareW_spec

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let essentials : Array (Name × Array Name) := #[
    (``PCTSP.RuntimeDiscountedRound.uniform_rounding,
      #[``PCTSP.RuntimeZeroForest.build_spec,
        ``PCTSP.RuntimeZeroForest.build_time,
        ``PCTSP.RuntimeDirection.roundState_general_spec]),
    (``PCTSP.RuntimeMainOracle.exact_three_halves,
      #[``PCTSP.RuntimeDiscountedOptimize.exists_solver_from_oracle,
        ``PCTSP.RuntimeDiscountedSeparator.separateLinear_time,
        ``PCTSP.RuntimeDiscountedSeparator.separateLinear_spec,
        ``PCTSP.RuntimeLPFree.runBudgeted_point,
        ``PCTSP.RuntimeLPFree.run_spec]),
    (``PCTSP.RuntimeMainOracle.exact_strict_at_kko,
      #[``PCTSP.RuntimeLPFree.uniform_epigraph_strict_at_kko_from_ordinary,
        ``PCTSP.RuntimeMetricOutput.metricBranch_correct,
        ``PCTSP.RuntimeMetricOutput.metricBranch_time,
        ``PCTSP.RuntimeMetricInput.shortest_refines,
        ``PCTSP.RuntimeMetricInput.compress_refines,
        ``PCTSP.RuntimeMetricOutput.lift_spec]),
    (``PCTSP.RuntimeMainOracle.exact_mixed_at_kko,
      #[``PCTSP.RuntimeMixed.uniform_exact_kko_from_ordinary,
        ``PCTSP.RuntimeMixed.kko_mixed_transfer,
        ``PCTSP.RuntimeMixed.runWith_correct,
        ``PCTSP.RuntimeMixed.decodeResult_spec]),
    (``PCTSP.RuntimeMainOracle.compressed_three_halves,
      #[``PCTSP.RuntimeStrong.uniform_lpFree,
        ``PCTSP.RuntimeStrong.lpFreeCorrect,
        ``PCTSP.RuntimeDiscountedOptimize.exists_solver_from_oracle])]
  for (result,needed) in essentials do
    let state := deps env result
    for n in needed do
      if !state.contains n then throwError "Missing v10 dependency: {n} in {result}"
    logInfo m!"v10 dependency checks passed for {result}"
#print axioms PCTSP.RuntimeLPFree.TightExample.actual_tight
#print axioms PCTSP.RuntimeStrong.uniform_lpFree_oracle
#print axioms PCTSP.RuntimeStrong.standalone_oracle
#print axioms PCTSP.RuntimeOrdered.uniform_ordered_from_vertex
#print axioms PCTSP.ReverseTransfer.all_city_from_vertex
#print axioms PCTSP.RuntimeQuotaSeparator.separateLinear_spec
#print axioms PCTSP.RuntimeQuotaSeparator.rowBits

-- v11: check the new endpoints and the actual implementations they use.
#print axioms PCTSP.RuntimeMetricTour.uniform_matrix_three_halves
#print axioms PCTSP.RuntimeMetricTour.uniform_simple_three_halves
#print axioms PCTSP.RuntimeSubtour.solve_real_spec
#print axioms PCTSP.RuntimeSubtour.solveTree_spec
#print axioms PCTSP.RuntimeSubtour.strict_at_kko_from_rounder
#print axioms PCTSP.RuntimeMainFeasibility.exact_three_halves
#print axioms PCTSP.RuntimeMainFeasibility.exact_strict_at_kko_from_rounder
#print axioms PCTSP.RuntimeMainFeasibility.exact_mixed_at_kko_from_rounder
#print axioms PCTSP.RuntimeDiscountedOptimize.exists_laminarSolver_from_feasibility
#print axioms PCTSP.RuntimeDiscountedOptimize.runStandalone_laminar_spec
#print axioms PCTSP.RuntimeQuotaSeparator.exists_evenSolver_from_feasibility
#print axioms PCTSP.RuntimeQuotaSeparator.optimize_spec
#print axioms PCTSP.RuntimeQuotaSeparator.optimize_time
#print axioms PCTSP.RuntimeQuotaDirection.roundState_spec
#print axioms PCTSP.RuntimeMultiPortTape.compile_time
#print axioms PCTSP.RuntimeMultiPortTape.solve_time
#print axioms PCTSP.QuotaCounterexampleGeneral.arbitrary_drop_full
#print axioms PCTSP.FrankTardos.nativeCompress_correct
#print axioms PCTSP.FrankTardos.rawFind_time
#print axioms PCTSP.RuntimeStrong.native_reference_correct
#print axioms PCTSP.RuntimeStrong.native_compressed_three_halves
#print axioms PCTSP.RuntimeStrong.native_standalone_feasibility
#print axioms PCTSP.RuntimeLiBase.uniform_three_halves
#print axioms PCTSP.RuntimeLiRoute.uniform_three_halves
#print axioms PCTSP.RuntimeTwoTerminalCoreV11.shortest_support
#print axioms PCTSP.RuntimeTwoTerminalDiscountV11.optimize_time
#print axioms PCTSP.RuntimeTwoTerminalDiscountV11.optimize_spec

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let essentials : Array (Name × Array Name) := #[
    (``PCTSP.RuntimeMetricTour.uniform_matrix_three_halves,
      #[``PCTSP.RuntimeMetricTour.graphInput_time,
        ``PCTSP.RuntimeMetricTour.graphInput_pairMetric,
        ``PCTSP.RuntimeMetricTour.runShortcut_spec,
        ``PCTSP.RuntimePipeline.uniform_three_halves]),
    (``PCTSP.RuntimeMainFeasibility.exact_three_halves,
      #[``PCTSP.RuntimeDiscountedOptimize.exists_laminarSolver_from_feasibility,
        ``PCTSP.RuntimeOracleLP.latticeOptimize_spec,
        ``PCTSP.RuntimeOracleLP.latticeOptimize_time]),
    (``PCTSP.RuntimeMainFeasibility.exact_strict_at_kko_from_rounder,
      #[``PCTSP.RuntimeSubtour.solve_time,
        ``PCTSP.RuntimeSubtour.solve_spec,
        ``PCTSP.RuntimeDiscountedOptimize.exists_laminarSolver_from_feasibility]),
    (``PCTSP.RuntimeQuotaSeparator.optimize_spec,
      #[``PCTSP.RuntimeQuotaDirection.roundState_spec,
        ``PCTSP.RuntimeQuotaRestore.restore_general_spec,
        ``PCTSP.RuntimeQuotaLoop.solve_spec,
        ``PCTSP.RuntimeZeroForest.build_spec]),
    (``PCTSP.RuntimeStrong.native_reference_correct,
      #[``PCTSP.FrankTardos.nativeCompress_correct,
        ``PCTSP.RuntimeLPFree.Reference.optimize_correct])]
  for (result,needed) in essentials do
    let state := deps env result
    for n in needed do
      if !state.contains n then throwError "Missing v11 dependency: {n} in {result}"
    logInfo m!"v11 dependency checks passed for {result}"
#print axioms PCTSP.FrankTardos.nativeCompress_time
#print axioms PCTSP.RuntimeStrong.native_uniform_three_halves
#print axioms PCTSP.RuntimeStrong.native_uniform_standalone
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let result := ``PCTSP.RuntimeStrong.native_uniform_three_halves
  let state := deps env result
  for needed in #[``PCTSP.FrankTardos.nativeCompress_correct,
      ``PCTSP.FrankTardos.nativeCompress_time,
      ``PCTSP.FrankTardos.rawFind_time,
      ``PCTSP.FrankTardos.rawCompress_time,
      ``PCTSP.RuntimeDiscountedOptimize.exists_laminarSolver_from_feasibility,
      ``PCTSP.RuntimeStrong.uniform_lpFree] do
    if !state.contains needed then throwError "Missing v11 native FT dependency: {needed}"
  logInfo "v11 native FT endpoint uses actual compressor correctness, runtime and exact-feasibility optimization."

-- V12: check actual native solver dependencies in proof bodies.
#print axioms PCTSP.CapacityV12.capacities_vertex
#print axioms PCTSP.CapacityV12.capacities_distribution
#print axioms PCTSP.RuntimeRationalFeasV12.run_complete_of_cube
#print axioms PCTSP.RuntimeRationalFeasV12.run_time
#print axioms PCTSP.RuntimeIntegerThreshold.separateInteger_spec
#print axioms PCTSP.RuntimeThresholdNativeV12.solve_correct
#print axioms PCTSP.RuntimeThresholdNativeV12.solve_time
#print axioms PCTSP.RuntimeMainNativeV12.three_halves
#print axioms PCTSP.RuntimeMainNativeV12.compressed_three_halves
#print axioms PCTSP.RuntimeMainNativeV12.standalone
#print axioms PCTSP.RuntimeMainNativeV12.strict_at_kko
#print axioms PCTSP.RuntimeMainNativeV12.mixed_at_kko
#print axioms PCTSP.ProjectedBoxV12.phase_minimum_gap
#print axioms PCTSP.ProjectedBoxV12.exact_value
#print axioms PCTSP.FrankTardos.exists_countedReduce
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let target := ``PCTSP.RuntimeMainNativeV12.three_halves
  let state := deps env target
  for needed in #[``PCTSP.RuntimeThresholdNativeV12.solve_correct,
      ``PCTSP.RuntimeThresholdNativeV12.solve_time,
      ``PCTSP.RuntimeRationalFeasV12.run_complete_of_cube,
      ``PCTSP.RuntimeRationalFeasV12.run_time,
      ``PCTSP.RuntimeRationalFeasV12.quotient_valid,
      ``PCTSP.RuntimeIntegerThreshold.separateInteger_spec,
      ``PCTSP.RuntimeIntegerThreshold.cube_inside,
      ``PCTSP.RuntimeHalfMarginV12.rounding_exact] do
    if !state.contains needed then throwError "Missing v12 dependency: {needed}"
  logInfo "v12 native approximation endpoint uses the actual timed rational feasibility and integer-grid recovery."
#print axioms PCTSP.RuntimeStrong.exists_countedRun_packed
#print axioms PCTSP.RuntimeNativeCountedV12.standalone_counted
#print axioms PCTSP.RuntimeNativeCountedV12.growth_optimizer_counted
#print axioms PCTSP.ProjectedBoxV12.phase_correct
#print axioms PCTSP.ProjectedBoxV12.solveValue_correct
#print axioms PCTSP.ProjectedBoxV12.outer_calls
#print axioms PCTSP.ProjectedBoxV12.outer_lattice
#print axioms PCTSP.RuntimeQuotaThresholdV12.solve_correct
#print axioms PCTSP.RuntimeQuotaThresholdV12.search_time
#print axioms PCTSP.RuntimeMultiPortTape.native_join_live
#print axioms PCTSP.RuntimeStrong.runCap_poly
#print axioms PCTSP.RuntimeMultiPortTape.capCorrect
#print axioms PCTSP.RuntimeQuotaDirection.nativeRound_spec
#print axioms PCTSP.RuntimeQuotaDirection.nativeRound_time
#print axioms PCTSP.QuotaCapacityV12.capacities_vertex
#print axioms PCTSP.QuotaCapacityV12.capacities_distribution
#print axioms PCTSP.RuntimeQuotaThresholdV12.optimize_spec
#print axioms PCTSP.RuntimeQuotaThresholdV12.optimize_time
#print axioms PCTSP.RuntimeQuotaThresholdV12.nativeOptimize_spec
#print axioms PCTSP.RuntimeQuotaThresholdV12.nativeOptimize_time
#print axioms PCTSP.RuntimeLPFree.Counted.native_full_counted
#print axioms PCTSP.RuntimeLPFree.Counted.native_counted_three_halves
#print axioms PCTSP.RuntimeLPFree.Counted.fullCap_poly

#print axioms PCTSP.PartialParity.partial_parity
#print axioms PCTSP.PartialParity.correctParity_time
#print axioms PCTSP.PartialParity.correctParity_spec
#print axioms PCTSP.ProjectedBoxV12.forestRun_correct
#print axioms PCTSP.RuntimeProjected.value_pack
#print axioms PCTSP.RuntimeProjected.optimize_spec
#print axioms PCTSP.RuntimeProjected.standalone
#print axioms PCTSP.RuntimeProjected.three_halves
#print axioms PCTSP.RuntimeProjected.counted_three_halves
#print axioms PCTSP.RuntimeProjected.strict_transfer
#print axioms PCTSP.RuntimeProjected.mixed_transfer

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let state := deps env ``PCTSP.RuntimeProjected.counted_three_halves
  for needed in #[``PCTSP.RuntimeProjected.optimizer_correct,
      ``PCTSP.RuntimeProjected.protected_spec,
      ``PCTSP.RuntimeProjected.native_linked,
      ``PCTSP.RuntimeProjected.native_time,
      ``PCTSP.RuntimeThresholdNativeV12.solve_correct,
      ``PCTSP.RuntimeProjected.inner_time,
      ``PCTSP.RuntimeProjected.outer_time,
      ``PCTSP.RuntimeProjected.value_pack,
      ``PCTSP.RuntimeProjected.cap_pack,
      ``PCTSP.RuntimeProjected.decode_pack,
      ``PCTSP.RuntimeProjected.decode_time,
      ``PCTSP.ProjectedBoxV12.forestRun_correct,
      ``PCTSP.ProjectedBoxV12.solveValue_correct,
      ``PCTSP.TieBreaking.recover_eq,
      ``PCTSP.RuntimeLPFree.Counted.fullCap_poly,
      ``PCTSP.RuntimeStrong.exists_countedRun_packed] do
    if !state.contains needed then throwError "Missing projected solver dependency: {needed}"
  logInfo "Projected PCTSP uses the timed ordinary solver, guarded prices, forest recovery and counted compression."
#print axioms PCTSP.FreeInteriorExampleV6.half_optimal
#print axioms PCTSP.FreeInteriorExampleV6.half_vertex
#print axioms PCTSP.FreeInteriorExampleV6.two_forests
#print axioms PCTSP.FreeInteriorExampleV6.projected_not_vertex
#print axioms PCTSP.RoutingReduction.rooted_comparison
#print axioms PCTSP.RoutingReduction.small_cut_bound
#print axioms PCTSP.RoutingReduction.cluster_split
#print axioms PCTSP.RoutingReduction.basic_bound
#print axioms PCTSP.RoutingReduction.separate
#print axioms PCTSP.RoutingReduction.mem_plans
#print axioms PCTSP.RoutingReduction.Weave.enter
#print axioms PCTSP.RoutingReduction.multipath_bound
#print axioms PCTSP.RoutingReduction.strict_routing
#print axioms PCTSP.RoutingReduction.strict_ordered
#print axioms PCTSP.RoutingReduction.Phi.initial
#print axioms PCTSP.RoutingReduction.Phi.refinement
#print axioms PCTSP.RoutingReduction.pattern_sound
#print axioms PCTSP.RoutingReduction.phi_bound
#print axioms PCTSP.RoutingReduction.strict_phi

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let state := deps env ``PCTSP.RoutingReduction.strict_phi
  for needed in #[``PCTSP.RuntimeProjected.strict_transfer,
      ``PCTSP.RuntimeMetricTour.matrix_shortcut_spec,
      ``PCTSP.RoutingReduction.basic_bound,
      ``PCTSP.RoutingReduction.cell_bound,
      ``PCTSP.RoutingReduction.mem_plans,
      ``PCTSP.RoutingReduction.Weave.enter,
      ``PCTSP.RoutingReduction.multipath_bound,
      ``PCTSP.RoutingReduction.Phi.initial,
      ``PCTSP.RoutingReduction.refine_walks,
      ``PCTSP.RoutingReduction.pattern_sound,
      ``PCTSP.RoutingReduction.phi_bound] do
    if !state.contains needed then throwError "Missing routing dependency: {needed}"
  if state.contains ``PCTSP.RuntimeOrdered.LiMultiTransfer then
    throwError "Unexpected routing transfer hypothesis"
  logInfo "Strict routing uses projected PCTSP, prefix tables and the junction refinement."
#print axioms PCTSP.RoutingReduction.Tape.price_exact
#print axioms PCTSP.RoutingReduction.Tape.basic_time
#print axioms PCTSP.RoutingReduction.Tape.basic_pack
#print axioms PCTSP.RoutingReduction.Tape.runPlan_pack
#print axioms PCTSP.RoutingReduction.Tape.rounds_size
#print axioms PCTSP.RoutingReduction.Tape.build_pack
#print axioms PCTSP.RoutingReduction.Tape.multi_transfer
#print axioms PCTSP.RoutingReduction.Tape.strict_multi
#print axioms PCTSP.RoutingReduction.Tape.strict_ordered_time

-- PaperV13. Verify the surface statements and the proof terms used to
-- assemble them. A named theorem type can contain a conditional statement.
-- These checks supplement, rather than replace, reading the printed premises.
#print PCTSP.PaperV13.Vertex
#print PCTSP.PaperV13.Mixed
#print PCTSP.PaperV13.FixedTerminals
#print PCTSP.PaperV13.OrderedTours
#print PCTSP.RoutingReduction.Tape.PhiCorrect
#print PCTSP.RuntimeSubtour.GivenOptimalCorrect
#check PCTSP.PaperV13.three_halves
#check PCTSP.PaperV13.transfer
#check PCTSP.PaperV13.at_kko
#print axioms PCTSP.RoutingReduction.Tape.accepts_time
#print axioms PCTSP.RoutingReduction.Tape.accepts_iff
#print axioms PCTSP.RoutingReduction.Tape.phi_time
#print axioms PCTSP.RoutingReduction.Tape.phi_correct
#print axioms PCTSP.RoutingReduction.Tape.strict_phi_time
#print axioms PCTSP.PaperV13.three_halves
#print axioms PCTSP.PaperV13.transfer
#print axioms PCTSP.PaperV13.at_kko
#print axioms PCTSP.PaperV13.strict_constants

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let state := deps env ``PCTSP.PaperV13.at_kko
  for needed in #[``PCTSP.PaperV13.transfer,
      ``PCTSP.RuntimeProjected.strict_transfer,
      ``PCTSP.RuntimeProjected.mixed_transfer,
      ``PCTSP.RoutingReduction.Tape.multi_transfer,
      ``PCTSP.RoutingReduction.Tape.strict_multi,
      ``PCTSP.RoutingReduction.Tape.strict_ordered_time,
      ``PCTSP.RoutingReduction.Tape.strict_phi_time,
      ``PCTSP.RoutingReduction.Tape.phi_time,
      ``PCTSP.RoutingReduction.Tape.phi_correct,
      ``PCTSP.RoutingReduction.Tape.accepts_time,
      ``PCTSP.RoutingReduction.Tape.accepts_iff,
      ``PCTSP.RoutingReduction.Phi.refinement,
      ``PCTSP.RoutingReduction.pattern_sound,
      ``PCTSP.RoutingReduction.Tape.build_pack,
      ``PCTSP.RoutingReduction.Tape.price_exact,
      ``PCTSP.RoutingReduction.Tape.win_spec] do
    if !state.contains needed then throwError "Missing theorem in the final transfer: {needed}"
  logInfo "PaperV13.at_kko uses the proved timed multipath reduction, ordered-tour conversion and encoded Φ solver."

-- Each Palomar target must depend on its corresponding manuscript theorem.
#print axioms PCTSP.Challenge.three_halves
#print axioms PCTSP.Challenge.transfer
#print axioms PCTSP.Challenge.at_kko

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for (target, paper) in #[
      (``PCTSP.Challenge.three_halves, ``PCTSP.PaperV13.three_halves),
      (``PCTSP.Challenge.transfer, ``PCTSP.PaperV13.transfer),
      (``PCTSP.Challenge.at_kko, ``PCTSP.PaperV13.at_kko)] do
    if !(deps env target).contains paper then
      throwError "Missing manuscript dependency {paper} in {target}"
    logInfo m!"{target} uses {paper}"
