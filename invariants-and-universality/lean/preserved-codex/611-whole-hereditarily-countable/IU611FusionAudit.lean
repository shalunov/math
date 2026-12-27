import IU611WholeQHC

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
open IU16410 IU611 IU611.L IU611.Hjorth IU611.Fusion
universe u

#check (@IU611.printed_qhc_6_1_1 : ∀ {M : Sets.{u}} [_z : ZF M],
  Formula.holds M.mem (F.params M) F.positiveDeterminacy →
    Formula.holds M.mem (F.qhcParams M) F.qhc)
#check (@IU611.direct_qhc_6_1_1 : ∀ {M : Sets.{u}} [_z : ZF M],
  Formula.holds M.mem (F.params M) F.positiveDeterminacy →
    Formula.holds M.mem (F.qhcParams M) F.qhc)
#check (@IU611.native_qhc_6_1_1 : ∀ {M : Sets.{u}} [_z : ZF M], ADPlus M → QHC M)
#check (@IU611.quantified_qhc_6_1_1 : ∀ {M : Sets.{u}} [_z : ZF M], ADPlus M →
    ∃ c q w, Cantor M c ∧ IU611.Quotient M c q ∧ IsW M w ∧
      SubHC M w ∧ ¬ M.AtMost q w ∧ Simultaneous M w ∧ M.AtMost w w ∧
      ∀ s, SubHC M s →
        ((¬ M.AtMost q s) ↔ Simultaneous M s) ∧ (Simultaneous M s ↔ M.AtMost s w))
#check (@IU611.hcForward_6_1_1 : ∀ {M : Sets.{u}} [_z : ZF M], ADPlus M →
  ∀ c q S, IU611.Cantor M c → IU611.Quotient M c q → IU611.SubHC M S →
    ¬ M.AtMost q S → IU611.Simultaneous M S)
#check (@IU611.Fusion.hjorthFusion : ∀ {M : Sets.{u}} [_z : ZF M] {c r : M.obj},
  Natural M c → ADPlus M → Cantor M c → EquivalenceOn M c r → FusionGap M c r → Reduction M c r)
#check (@IU611.Fusion.noRemainder : ∀ {M : Sets.{u}} [_z : ZF M] {c q s : M.obj},
  ¬ Remainder M c q s)
#check @IU611.Hjorth.degreeHierarchy
#check @IU611.Hjorth.localClosure
#check @IU611.Hjorth.forwardIff
#check @IU611.Hjorth.pointwiseProgress
#check @IU611.Hjorth.languageProgress
#check @IU611.Martin.minimumOfRealImage
#check @IU611.Martin.caseITransfer
#check @IU611.Martin.codedAlternative
#check @IU611.Martin.languageResult
#check @IU611.L.languageObstructions
#check @IU611.L.Kernel.noReduction
#check @IU611.L.Kernel.pattern
#check @IU611.Martin.ReadsGraph.correct
#check @IU611.Martin.ReadsGraph.restrict
#check @IU611.L.sharpHC
#check @IU611.Native.literal_simultaneous_of_ordinal_decoder
#check @IU611.qhc_verified
#check @IU611.qhc_two_to_three
#check @IU611.noInjectionPower
#check @IU611.F.adPlusH
#check @IU611.F.statementH
#check @IU611.Inclusion.noInjectionDown
#check @IU611.Inclusion.assignmentUp
#check @IU611.Fusion.packetName
#check @IU611.Fusion.correlatedTruth
#check @IU611.Fusion.noPositiveName
#check @IU611.Fusion.gridInequivalence
#check @IU611.Fusion.sequenceFrom
#check @IU611.Fusion.tailMeets
#check @IU611.Fusion.splitMeets
#check @IU611.Fusion.branchMap
#check @IU611.Fusion.worldReduction
#check @IU611.Fusion.hjorthAlternative
#check @IU611.Fusion.positiveSelf
#check @IU611.Fusion.regionalMap
#check @IU611.Fusion.DoubleCode.cell
#check @IU611.Fusion.rootCoverage
#check @IU611.Fusion.rootWellOrder
#check @IU611.Fusion.rootAssignment
#check @IU611.Fusion.projectionsExist
#check @IU611.Fusion.noVertical
#check @IU611.Fusion.simultaneousForward
#check @IU611.Fusion.packetCoverage
#check @IU611.Fusion.codingFailure
#print IU611.ZF
#print IU611.AD
#print IU611.DCR
#print IU611.OrdinalAD
#print IU611.InfinityBorel
#print IU611.ADPlus
#print IU611.TC
#print IU611.HC
#print IU611.SubHC
#print IU611.Cantor
#print IU611.E0
#print IU611.Quotient
#print IU611.Simultaneous
#print IU611.WellOrder
#print IU611.IsW
#print IU611.QHC
#print IU611.L.Reduction
#print IU611.Hjorth.FusionGap
#print IU611.Hjorth.Omission
#print IU611.Hjorth.PatternGap
#print IU611.Hjorth.Forward
#print IU611.Hjorth.Remainder
#print IU611.Hjorth.Reflected
#print IU611.Fusion.Records
#print IU611.Fusion.Meets
#print IU611.Fusion.Traceable
#print IU611.Fusion.Row
#print IU611.Fusion.Stage
#print IU611.Fusion.VerticalMap
#print IU611.Fusion.RootLabel
#print IU611.Fusion.Earlier
#print IU611.Fusion.RootOrder
#print IU611.Fusion.DoubleCode
#print IU611.Fusion.PointProjection
#print IU611.Fusion.CodingFailure
#print axioms IU611.Fusion.Opposes
#print axioms IU611.Fusion.ErrorAt
#print axioms IU611.Fusion.Clause
#print axioms IU611.Fusion.Table
#print axioms IU611.Fusion.errorD
#print axioms IU611.Fusion.clauseD
#print axioms IU611.Fusion.tableD
#print axioms IU611.Fusion.oppositeIff
#print axioms IU611.Fusion.sameClause
#print axioms IU611.Fusion.Table.agree
#print axioms IU611.Fusion.edges
#print axioms IU611.Fusion.Table.grow
#print axioms IU611.Fusion.tableExists
#print axioms IU611.Fusion.Meets
#print axioms IU611.Fusion.Hit
#print axioms IU611.Fusion.avoidDense
#print axioms IU611.Fusion.negHit
#print axioms IU611.Fusion.Visits
#print axioms IU611.Fusion.visitsUp
#print axioms IU611.Fusion.chainMeets
#print axioms IU611.Fusion.Records
#print axioms IU611.Fusion.digitDown
#print axioms IU611.Fusion.lockDown
#print axioms IU611.Fusion.chainRecords
#print axioms IU611.Fusion.recordsLeaf
#print axioms IU611.Fusion.Traceable
#print axioms IU611.Fusion.traceVisits
#print axioms IU611.Fusion.Traced
#print axioms IU611.Fusion.traceHit
#print axioms IU611.Fusion.stepTable
#print axioms IU611.Fusion.childTransfer
#print axioms IU611.Fusion.valueTransfer
#print axioms IU611.Fusion.treeProof
#print axioms IU611.Fusion.genericTruth
#print axioms IU611.Fusion.packetTruth
#print axioms IU611.Fusion.packetName
#print axioms IU611.Fusion.Pairs
#print axioms IU611.Fusion.Pairs.sub
#print axioms IU611.Fusion.Pairs.get
#print axioms IU611.Fusion.zipUnique
#print axioms IU611.Fusion.NodeFormula
#print axioms IU611.Fusion.NodeTest
#print axioms IU611.Fusion.pureNode
#print axioms IU611.Fusion.nodeIff
#print axioms IU611.Fusion.nodeTrue
#print axioms IU611.Fusion.nodeCut
#print axioms IU611.Fusion.Cylinder
#print axioms IU611.Fusion.cylinderCut
#print axioms IU611.Fusion.pairBitCut
#print axioms IU611.Fusion.pointLeaf
#print axioms IU611.Fusion.Point
#print axioms IU611.Fusion.pointNeg
#print axioms IU611.Fusion.pointStep
#print axioms IU611.Fusion.pointAll
#print axioms IU611.Fusion.Certifies
#print axioms IU611.Fusion.pointRoot
#print axioms IU611.Fusion.certifiedHit
#print axioms IU611.Fusion.correlatedTruth
#print axioms IU611.Fusion.Along
#print axioms IU611.Fusion.alongIff
#print axioms IU611.Fusion.liveAt
#print axioms IU611.Fusion.coordinateFunctions
#print axioms IU611.Fusion.filterRecords
#print axioms IU611.Fusion.Projection
#print axioms IU611.Fusion.Image
#print axioms IU611.Fusion.Projection.meets
#print axioms IU611.Fusion.Projection.traced
#print axioms IU611.Fusion.actualFilter
#print axioms IU611.Fusion.Flip
#print axioms IU611.Fusion.flipD
#print axioms IU611.Fusion.flipPure
#print axioms IU611.Fusion.Flip.sub
#print axioms IU611.Fusion.Flip.rev
#print axioms IU611.Fusion.Partners
#print axioms IU611.Fusion.partnersExist
#print axioms IU611.Fusion.Partners.pairs
#print axioms IU611.Fusion.Partners.edge
#print axioms IU611.Fusion.twinReverse
#print axioms IU611.Fusion.Partners.orient
#print axioms IU611.Fusion.Side
#print axioms IU611.Fusion.Panel
#print axioms IU611.Fusion.partnerPanel
#print axioms IU611.Fusion.within
#print axioms IU611.Fusion.badSub
#print axioms IU611.Fusion.decideGrid
#print axioms IU611.Fusion.sideExists
#print axioms IU611.Fusion.Frame3
#print axioms IU611.Fusion.Contact
#print axioms IU611.Fusion.Trio
#print axioms IU611.Fusion.Frame3.changeSide
#print axioms IU611.Fusion.Frame3.contact
#print axioms IU611.Fusion.Frame3.face
#print axioms IU611.Fusion.sideSlice
#print axioms IU611.Fusion.productPair
#print axioms IU611.Fusion.Orient
#print axioms IU611.Fusion.SideLe
#print axioms IU611.Fusion.PairLe
#print axioms IU611.Fusion.orientIff
#print axioms IU611.Fusion.sideDef
#print axioms IU611.Fusion.projectSide
#print axioms IU611.Fusion.unproduct
#print axioms IU611.Fusion.Frame3.liftSide
#print axioms IU611.Fusion.Frame3.projectSide
#print axioms IU611.Fusion.Frame3.liftPair
#print axioms IU611.Fusion.Frame3.projectPair
#print axioms IU611.Fusion.trioExists
#print axioms IU611.Fusion.firstTrio
#print axioms IU611.Fusion.pairSmall
#print axioms IU611.Fusion.smallTrio
#print axioms IU611.Fusion.pairDecides
#print axioms IU611.Fusion.gridLive
#print axioms IU611.Fusion.tripleCommon
#print axioms IU611.Fusion.sameBit
#print axioms IU611.Fusion.readFromTwo
#print axioms IU611.Fusion.attackTriple
#print axioms IU611.Fusion.noPositiveName
#print axioms IU611.Fusion.gridInequivalence
#print axioms IU611.Fusion.splitBit
#print axioms IU611.Fusion.finiteOD
#print axioms IU611.Fusion.finiteInner
#print axioms IU611.Fusion.fullBits
#print axioms IU611.Fusion.subStep
#print axioms IU611.Fusion.growSub
#print axioms IU611.Fusion.bitBefore
#print axioms IU611.Fusion.Combined
#print axioms IU611.Fusion.Covers
#print axioms IU611.Fusion.coversD
#print axioms IU611.Fusion.finiteMeet
#print axioms IU611.Fusion.Three
#print axioms IU611.Fusion.finiteSquare
#print axioms IU611.Fusion.Cross
#print axioms IU611.Fusion.Row
#print axioms IU611.Fusion.Stage
#print axioms IU611.Fusion.Stages
#print axioms IU611.Fusion.rowD
#print axioms IU611.Fusion.stageD
#print axioms IU611.Fusion.stagesExist
#print axioms IU611.Fusion.Stage.restrict
#print axioms IU611.Fusion.Row.entry
#print axioms IU611.Fusion.Row.real
#print axioms IU611.Fusion.Row.index
#print axioms IU611.Fusion.startingStage
#print axioms IU611.Fusion.Fibre
#print axioms IU611.Fusion.Joint
#print axioms IU611.Fusion.fibreExists
#print axioms IU611.Fusion.jointExists
#print axioms IU611.Fusion.restrictFibre
#print axioms IU611.Fusion.InsideJoint
#print axioms IU611.Fusion.restrictJoint
#print axioms IU611.Fusion.RowLink
#print axioms IU611.Fusion.SplitSet
#print axioms IU611.Fusion.Projects
#print axioms IU611.Fusion.splitsExist
#print axioms IU611.Fusion.World
#print axioms IU611.Fusion.World.cross
#print axioms IU611.Fusion.World.refineSplit
#print axioms IU611.Fusion.CrossHit
#print axioms IU611.Fusion.JointHit
#print axioms IU611.Fusion.World.fork
#print axioms IU611.Fusion.World.makeJoint
#print axioms IU611.Fusion.Adds
#print axioms IU611.Fusion.addsIff
#print axioms IU611.Fusion.cancelAdd
#print axioms IU611.Fusion.RowRead
#print axioms IU611.Fusion.Splice
#print axioms IU611.Fusion.Splice.read
#print axioms IU611.Fusion.rowUnique
#print axioms IU611.Fusion.spliceExists
#print axioms IU611.Fusion.spliceRow
#print axioms IU611.Fusion.Bind
#print axioms IU611.Fusion.Next
#print axioms IU611.Fusion.Crosses
#print axioms IU611.Fusion.World.combine
#print axioms IU611.Fusion.Splice.left
#print axioms IU611.Fusion.Splice.right
#print axioms IU611.Fusion.World.next
#print axioms IU611.Fusion.Refines
#print axioms IU611.Fusion.refineSelf
#print axioms IU611.Fusion.Refines.trans
#print axioms IU611.Fusion.refineUp
#print axioms IU611.Fusion.denseCommon
#print axioms IU611.Fusion.Schedule
#print axioms IU611.Fusion.eventuallyRefines
#print axioms IU611.Fusion.scheduleExists
#print axioms IU611.Fusion.Pass
#print axioms IU611.Fusion.addedUp
#print axioms IU611.Fusion.FullAt
#print axioms IU611.Fusion.fullLocal
#print axioms IU611.Fusion.nextUp
#print axioms IU611.Fusion.crossesUp
#print axioms IU611.Fusion.jointUp
#print axioms IU611.Fusion.addedEdgeD
#print axioms IU611.Fusion.Bank
#print axioms IU611.Fusion.stageBank
#print axioms IU611.Fusion.Move
#print axioms IU611.Fusion.moveDef
#print axioms IU611.Fusion.moveExists
#print axioms IU611.Fusion.Sequence
#print axioms IU611.Fusion.sequenceFrom
#print axioms IU611.Fusion.sequenceExists
#print axioms IU611.Fusion.Sequence.row
#print axioms IU611.Fusion.Prefix
#print axioms IU611.Fusion.prefixExists
#print axioms IU611.Fusion.Prefix.unique
#print axioms IU611.Fusion.Prefix.sub
#print axioms IU611.Fusion.Prefix.zero
#print axioms IU611.Fusion.Prefix.one
#print axioms IU611.Fusion.Tail
#print axioms IU611.Fusion.Often
#print axioms IU611.Fusion.natLe
#print axioms IU611.Fusion.maxNat
#print axioms IU611.Fusion.oneAt
#print axioms IU611.Fusion.tailOf
#print axioms IU611.Fusion.oftenOf
#print axioms IU611.Fusion.Same
#print axioms IU611.Fusion.Seen
#print axioms IU611.Fusion.Bounds
#print axioms IU611.Fusion.sameD
#print axioms IU611.Fusion.boundsD
#print axioms IU611.Fusion.seenIff
#print axioms IU611.Fusion.PredRow
#print axioms IU611.Fusion.predRows
#print axioms IU611.Fusion.seenBack
#print axioms IU611.Fusion.later
#print axioms IU611.Fusion.Follow
#print axioms IU611.Fusion.traceFollow
#print axioms IU611.Fusion.space
#print axioms IU611.Fusion.StageImage
#print axioms IU611.Fusion.stageImageExists
#print axioms IU611.Fusion.imageUp
#print axioms IU611.Fusion.atStage
#print axioms IU611.Fusion.followMeets
#print axioms IU611.Fusion.tailMeets
#print axioms IU611.Fusion.splitMeets
#print axioms IU611.Fusion.Settled
#print axioms IU611.Fusion.Output
#print axioms IU611.Fusion.outputDef
#print axioms IU611.Fusion.sameSelf
#print axioms IU611.Fusion.recorded
#print axioms IU611.Fusion.outputUnique
#print axioms IU611.Fusion.World.pairs
#print axioms IU611.Fusion.World.pairLive
#print axioms IU611.Fusion.World.gridLive
#print axioms IU611.Fusion.branchMap
#print axioms IU611.Fusion.readBranch
#print axioms IU611.Fusion.worldReduction
#print axioms IU611.Fusion.reduceGap
#print axioms IU611.Fusion.hjorthFusion
#print axioms IU611.Fusion.dichotomy
#print axioms IU611.Fusion.Under
#print axioms IU611.Fusion.boundedRow
#print axioms IU611.Fusion.boundedRows
#print axioms IU611.Fusion.boxedNat
#print axioms IU611.Fusion.natAddress
#print axioms IU611.Fusion.Mark
#print axioms IU611.Fusion.Marks
#print axioms IU611.Fusion.marking
#print axioms IU611.Fusion.twoNeOne
#print axioms IU611.Fusion.marksDom
#print axioms IU611.Fusion.marksRoot
#print axioms IU611.Fusion.marksRel
#print axioms IU611.Fusion.Pointed
#print axioms IU611.Fusion.pointedUnique
#print axioms IU611.Fusion.pointedOnto
#print axioms IU611.Fusion.Select
#print axioms IU611.Fusion.selectUnique
#print axioms IU611.Fusion.transEmpty
#print axioms IU611.Fusion.realOnto
#print axioms IU611.Fusion.presentationPure
#print axioms IU611.Fusion.pointedPure
#print axioms IU611.Fusion.realOntoOD
#print axioms IU611.Fusion.kernelOD
#print axioms IU611.Fusion.countableKernelSmall
#print axioms IU611.Fusion.homogeneousOD
#print axioms IU611.Fusion.hjorthAlternative
#print axioms IU611.Fusion.selectedOnS
#print axioms IU611.Fusion.NoCell
#print axioms IU611.Fusion.noCell
#print axioms IU611.Fusion.ThinGap
#print axioms IU611.Fusion.thinGap
#print axioms IU611.Fusion.Narrow
#print axioms IU611.Fusion.orbitRanges
#print axioms IU611.Fusion.noNarrow
#print axioms IU611.Fusion.NoCells
#print axioms IU611.Fusion.cellsExist
#print axioms IU611.Fusion.allOD
#print axioms IU611.Fusion.cellPanel
#print axioms IU611.Fusion.newGrid
#print axioms IU611.Fusion.freeInequivalence
#print axioms IU611.Fusion.missingCell
#print axioms IU611.Fusion.localCells
#print axioms IU611.Fusion.Label
#print axioms IU611.Fusion.labelD
#print axioms IU611.Fusion.labelUnique
#print axioms IU611.Fusion.labelAvailable
#print axioms IU611.Fusion.Chosen
#print axioms IU611.Fusion.chosenD
#print axioms IU611.Fusion.chosenUnique
#print axioms IU611.Fusion.chosenExists
#print axioms IU611.Fusion.Ranking
#print axioms IU611.Fusion.rankingExists
#print axioms IU611.Fusion.Ranking.unique
#print axioms IU611.Fusion.Ranking.rep
#print axioms IU611.Fusion.rankRange
#print axioms IU611.Fusion.Ahead
#print axioms IU611.Fusion.aheadIff
#print axioms IU611.Fusion.rankEqual
#print axioms IU611.Fusion.joinLift
#print axioms IU611.Fusion.joinedInner
#print axioms IU611.Fusion.joinedHierarchy
#print axioms IU611.Fusion.labelTransport
#print axioms IU611.Fusion.chosenTransport
#print axioms IU611.Fusion.aheadTransport
#print axioms IU611.Fusion.Before
#print axioms IU611.Fusion.beforeIff
#print axioms IU611.Fusion.pureHolds
#print axioms IU611.Fusion.pureRead
#print axioms IU611.Fusion.pureSeed
#print axioms IU611.Fusion.pureLabel
#print axioms IU611.Fusion.pureChosen
#print axioms IU611.Fusion.pureBefore
#print axioms IU611.Fusion.Winner
#print axioms IU611.Fusion.winnerExists
#print axioms IU611.Fusion.winnerUnique
#print axioms IU611.Fusion.ordinalWinner
#print axioms IU611.Fusion.packetCoverage
#print axioms IU611.Fusion.exactArchiveOD
#print axioms IU611.Fusion.keptTag
#print axioms IU611.Fusion.keptPacket
#print axioms IU611.Fusion.ZipSet
#print axioms IU611.Fusion.RelativeCode
#print axioms IU611.Fusion.zippedOD
#print axioms IU611.Fusion.zippedPacket
#print axioms IU611.Fusion.CodingFailure
#print axioms IU611.Fusion.codingFailure
#print axioms IU611.Fusion.Flat
#print axioms IU611.Fusion.Flat.nonempty
#print axioms IU611.Fusion.Flat.inC
#print axioms IU611.Fusion.Flat.live
#print axioms IU611.Fusion.Flat.pairs
#print axioms IU611.Fusion.Flat.gridAt
#print axioms IU611.Fusion.Flat.triAt
#print axioms IU611.Fusion.Flat.trio
#print axioms IU611.Fusion.Flat.vertical
#print axioms IU611.Fusion.Flat.face
#print axioms IU611.Fusion.Flat.oriented
#print axioms IU611.Fusion.Flat.lift
#print axioms IU611.Fusion.Flat.proj
#print axioms IU611.Fusion.flatSmall
#print axioms IU611.Fusion.readFromThree
#print axioms IU611.Fusion.Interprets
#print axioms IU611.Fusion.positiveSelf
#print axioms IU611.Fusion.Stage.enlarge
#print axioms IU611.Fusion.initialSquare
#print axioms IU611.Fusion.decidedSquare
#print axioms IU611.Fusion.VerticalMap
#print axioms IU611.Fusion.regionalMap
#print axioms IU611.Fusion.splitOD
#print axioms IU611.Fusion.relationOD
#print axioms IU611.Fusion.meetOD
#print axioms IU611.Fusion.DoubleCode
#print axioms IU611.Fusion.DoubleCode.cell
#print axioms IU611.Fusion.RootLabel
#print axioms IU611.Fusion.rootLabelD
#print axioms IU611.Fusion.rootLabelUnique
#print axioms IU611.Fusion.fibreInModel
#print axioms IU611.Fusion.rootCoverage
#print axioms IU611.Fusion.RootChosen
#print axioms IU611.Fusion.rootChosenD
#print axioms IU611.Fusion.rootChosenUnique
#print axioms IU611.Fusion.rootChosenExists
#print axioms IU611.Fusion.RootRanking
#print axioms IU611.Fusion.rootRankingExists
#print axioms IU611.Fusion.RootRanking.unique
#print axioms IU611.Fusion.RootRanking.rep
#print axioms IU611.Fusion.rootRankRange
#print axioms IU611.Fusion.RootAhead
#print axioms IU611.Fusion.rootAheadIff
#print axioms IU611.Fusion.rootRankEqual
#print axioms IU611.Fusion.Earlier
#print axioms IU611.Fusion.earlierD
#print axioms IU611.Fusion.rootMinimum
#print axioms IU611.Fusion.RootOrder
#print axioms IU611.Fusion.rootOrderD
#print axioms IU611.Fusion.rootOrderUnique
#print axioms IU611.Fusion.rootWellOrder
#print axioms IU611.Fusion.rootAssignment
#print axioms IU611.Fusion.PointProjection
#print axioms IU611.Fusion.memberHC
#print axioms IU611.Fusion.projectionsExist
#print axioms IU611.Fusion.noVertical
#print axioms IU611.Fusion.simultaneousForward
#print axioms IU611.Fusion.noRemainder
#print axioms IU611.Fusion.noReflected
#print axioms IU611.hcForward_6_1_1
#print axioms IU611.native_qhc_6_1_1
#print axioms IU611.direct_qhc_6_1_1
#print axioms IU611.printed_qhc_6_1_1
#print axioms IU611.quantified_qhc_6_1_1
#print axioms IU611.Hjorth.degreeHierarchy
#print axioms IU611.Hjorth.localClosure
#print axioms IU611.Hjorth.forwardIff
#print axioms IU611.Hjorth.pointwiseProgress
#print axioms IU611.Hjorth.languageProgress
#print axioms IU611.Martin.minimumOfRealImage
#print axioms IU611.Martin.caseITransfer
#print axioms IU611.Martin.codedAlternative
#print axioms IU611.Martin.languageResult
#print axioms IU611.L.languageObstructions
#print axioms IU611.L.Kernel.noReduction
#print axioms IU611.L.Kernel.pattern
#print axioms IU611.Martin.ReadsGraph.correct
#print axioms IU611.Martin.ReadsGraph.restrict
#print axioms IU611.L.sharpHC
#print axioms IU611.Native.literal_simultaneous_of_ordinal_decoder
#print axioms IU611.qhc_verified
#print axioms IU611.qhc_two_to_three
#print axioms IU611.noInjectionPower
#print axioms IU611.F.adPlusH
#print axioms IU611.F.statementH
#print axioms IU611.Inclusion.noInjectionDown
#print axioms IU611.Inclusion.assignmentUp
