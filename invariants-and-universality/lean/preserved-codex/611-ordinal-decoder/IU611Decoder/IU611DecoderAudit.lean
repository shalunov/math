import IU611ObstructionAnalysis
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
open IU16410 IU611 IU611.L
universe u

#check (@IU611.L.languageObstructions : ∀ {M : Sets.{u}} [_z : ZF M],
  Formula.holds M.mem (F.params M) F.positiveDeterminacy →
  ¬ Formula.holds M.mem (F.qhcParams M) F.qhc →
  ∃ C Q S, Cantor M C ∧ IU611.Quotient M C Q ∧ SubHC M S ∧ ¬ M.AtMost Q S ∧
    ¬ Simultaneous M S ∧
    ∃ T, ∃ ht : TC M (M.power C) T,
      let N := model ht.2.1
      let j := inc ht.2.1
      ∃ _z : ZF N, ∃ c q s, j.up c = C ∧ j.up q = Q ∧ j.up s = S ∧
        InnerObstruction N c q s)
#check (@IU611.L.injectionOD : ∀ {M : Sets.{u}} [_z : ZF M] {b c d s : M.obj},
  ADPlus M → Cantor M c → SubHC M s → M.Ordinal d → RealImage M c d →
  M.Map b s (M.power d) → ∃ u, Ordinals M u ∧ RelativeOD M u u b)
#check (@IU611.L.ordinalDecoding : ∀ {M : Sets.{u}} [_z : ZF M] {a x u : M.obj},
  RelativeOD M u a x ↔ ∃ i, M.Ordinal i ∧ EvalOD M u a i x)
#check @IU611.Native.order_spec_exists
#check @IU611.Native.order_to_original
#check @IU611.Native.order_spec_well_orders
#check @IU611.Native.literal_simultaneous_of_ordinal_decoder
#check @IU611.qhc_verified
#check @IU611.F.adPlusH
#check @IU611.F.statementH
#check @IU611.L.sharpHC
#check @IU611.Inclusion.noInjectionDown
#check @IU611.Inclusion.assignmentUp
#check @IU611.L.counterexampleAnalysis
#check @IU611.L.naturalModel
#check @IU611.L.levelAgreement
#check @IU611.L.derivesInner
#check @IU611.L.truthAgreement
#check @IU611.L.realCollapseOD
#check @IU611.L.realSetOD
#check @IU611.L.VClosed.reflect
#check @IU611.L.replaceTag
#check @IU611.L.PatternData.assignment
#check @IU611.L.PatternData.atRoot
#check @IU611.L.orderedByExists
#check @IU611.L.OrderedBy.wellOrder
#check @IU611.L.coveredAssignment
#check @IU611.L.IndexTable.exact
#check @IU611.L.Kernel.obstructions
#check @IU611.L.invariantTests
#check @IU611.L.Separates.shorten
#check @IU611.L.Separates.thin
#check @IU611.L.Kernel.patternData
#check @IU611.L.derivesOuter
#check @IU611.L.EvalOD.functional
#check @IU611.L.Derives.express
#check @IU611.L.OrdList.express
#check @IU611.L.Interpret.unique
#check @IU611.L.encodeExists
#check @IU611.L.Encode.inj
#print IU611.QHC
#print IU611.ADPlus
#print IU611.Simultaneous
#print IU611.Native.Decoder
#print IU611.L.InnerObstruction
#print IU611.L.Natural
#print IU611.L.PatternException
#print IU611.L.CountableException
#print IU611.L.Indistinguishable
#print IU611.L.Twin
#print IU611.L.Separates
#print IU611.L.Reduction
#print IU611.L.PatternData
#print IU611.L.OrderedBy
#print IU611.L.IndexTable
#print IU611.L.reader
#print IU611.L.Registers
#print IU611.L.RelativeOD
#print IU611.L.DefinesAt
#print IU611.L.Realizes
#print IU611.L.EvalOD
#print IU611.L.VStage
#print IU611.L.Interpret
#print IU611.L.Tag
#print IU611.L.AtRoot
#print axioms IU611.L.Peak
#print axioms IU611.L.Prior
#print axioms IU611.L.Box
#print axioms IU611.L.D.peak
#print axioms IU611.L.D.prior
#print axioms IU611.L.D.box
#print axioms IU611.L.peakExists
#print axioms IU611.L.Peak.ord
#print axioms IU611.L.Peak.unique
#print axioms IU611.L.boxExists
#print axioms IU611.L.Peak.rel
#print axioms IU611.L.Peak.compare
#print axioms IU611.L.priorTrans
#print axioms IU611.L.Box.down
#print axioms IU611.L.Box.first
#print axioms IU611.L.Numbering
#print axioms IU611.L.D.numbering
#print axioms IU611.L.Box.numbering
#print axioms IU611.L.Numbering.ord
#print axioms IU611.L.Numbering.overlap
#print axioms IU611.L.Address
#print axioms IU611.L.Encode
#print axioms IU611.L.D.encode
#print axioms IU611.L.encodeExists
#print axioms IU611.L.Address.unique
#print axioms IU611.L.Address.distinct
#print axioms IU611.L.Encode.inj
#print axioms IU611.L.Add
#print axioms IU611.L.TermStep
#print axioms IU611.L.Stable
#print axioms IU611.L.Interpret
#print axioms IU611.L.Expressible
#print axioms IU611.L.D.termStep
#print axioms IU611.L.D.interpret
#print axioms IU611.L.D.expressible
#print axioms IU611.L.TermStep.mono
#print axioms IU611.L.Stable.includes
#print axioms IU611.L.interpretLeaf
#print axioms IU611.L.interpretAdd
#print axioms IU611.L.interpretStep
#print axioms IU611.L.Interpret.invert
#print axioms IU611.L.Interpret.unique
#print axioms IU611.L.expressOrd
#print axioms IU611.L.Expressible.add
#print axioms IU611.L.Expressible.single
#print axioms IU611.L.Expressible.pair
#print axioms IU611.L.Expressible.ordered
#print axioms IU611.L.Node.express
#print axioms IU611.L.Derives.express
#print axioms IU611.L.OrdList
#print axioms IU611.L.D.ordList
#print axioms IU611.L.OrdList.express
#print axioms IU611.L.VLaw
#print axioms IU611.L.vLawExists
#print axioms IU611.L.cum
#print axioms IU611.L.VStage
#print axioms IU611.L.D.vStage
#print axioms IU611.L.vExists
#print axioms IU611.L.VStage.unique
#print axioms IU611.L.VStage.mem
#print axioms IU611.L.VStage.mono
#print axioms IU611.L.VStage.trans
#print axioms IU611.L.VStage.succ
#print axioms IU611.L.vCoversStep
#print axioms IU611.L.Spread
#print axioms IU611.L.spreadExists
#print axioms IU611.L.spreadRule
#print axioms IU611.L.transitiveCover
#print axioms IU611.L.tcExists
#print axioms IU611.L.classInduction
#print axioms IU611.L.vCovers
#print axioms IU611.L.vBounds
#print axioms IU611.L.Tail
#print axioms IU611.L.Realizes
#print axioms IU611.L.DefinesAt
#print axioms IU611.L.RelativeOD
#print axioms IU611.L.Description
#print axioms IU611.L.EvalOD
#print axioms IU611.L.D.tail
#print axioms IU611.L.D.realizes
#print axioms IU611.L.D.definesAt
#print axioms IU611.L.D.relativeOD
#print axioms IU611.L.D.evalOD
#print axioms IU611.L.DefinesAt.unique
#print axioms IU611.L.EvalOD.functional
#print axioms IU611.L.ordinalDecoding
#print axioms IU611.L.Registers
#print axioms IU611.L.reader
#print axioms IU611.L.SufficesTo
#print axioms IU611.L.IndexTable
#print axioms IU611.L.D.sufficesTo
#print axioms IU611.L.D.indexTable
#print axioms IU611.L.sufficientOrdinal
#print axioms IU611.L.indexTableExists
#print axioms IU611.L.IndexTable.unique
#print axioms IU611.L.IndexTable.exact
#print axioms IU611.L.OrderedBy
#print axioms IU611.L.CoveredBy
#print axioms IU611.L.D.tc
#print axioms IU611.L.D.orderSpec
#print axioms IU611.L.D.orderedBy
#print axioms IU611.L.D.coveredBy
#print axioms IU611.L.orderedByExists
#print axioms IU611.L.OrderedBy.unique
#print axioms IU611.L.OrderedBy.wellOrder
#print axioms IU611.L.CoveredPart
#print axioms IU611.L.coveredPartExists
#print axioms IU611.L.coveredAssignment
#print axioms IU611.L.missingDefinition
#print axioms IU611.L.Pull
#print axioms IU611.L.Lift
#print axioms IU611.L.indexMap
#print axioms IU611.L.liftExists
#print axioms IU611.L.Pushes.zero
#print axioms IU611.L.Pushes.next
#print axioms IU611.L.Pull.lift
#print axioms IU611.L.D.pull
#print axioms IU611.L.Matching
#print axioms IU611.L.pull_iff
#print axioms IU611.L.Truth
#print axioms IU611.L.D.truth
#print axioms IU611.L.truthFalse
#print axioms IU611.L.Truth.imp
#print axioms IU611.L.Truth.neg
#print axioms IU611.L.Truth.conj
#print axioms IU611.L.Truth.all
#print axioms IU611.L.Truth.ex
#print axioms IU611.L.atomicEq
#print axioms IU611.L.atomicMem
#print axioms IU611.L.Movable
#print axioms IU611.L.D.movable
#print axioms IU611.L.Atom.movable
#print axioms IU611.L.Movable.bind
#print axioms IU611.L.Truth.reindex
#print axioms IU611.L.iffStage
#print axioms IU611.L.pairStage
#print axioms IU611.L.extend
#print axioms IU611.L.opStage
#print axioms IU611.L.edgeStage
#print axioms IU611.L.stageComponents
#print axioms IU611.L.edgeTruth
#print axioms IU611.L.Shift
#print axioms IU611.L.shiftExists
#print axioms IU611.L.shiftPull
#print axioms IU611.L.Pushes.member
#print axioms IU611.L.realizeMember
#print axioms IU611.L.Projects
#print axioms IU611.L.projectTruth
#print axioms IU611.L.RelativeOD.lookup
#print axioms IU611.L.ClosureGraph
#print axioms IU611.L.closureGraphExists
#print axioms IU611.L.ClosureGraph.at
#print axioms IU611.L.ClosureGraph.relative
#print axioms IU611.L.ODDefect
#print axioms IU611.L.odDefect
#print axioms IU611.L.FailureAtPattern
#print axioms IU611.L.Kernel.failureAtPattern
#print axioms IU611.L.RelUp
#print axioms IU611.L.Transparent
#print axioms IU611.L.transparentInc
#print axioms IU611.L.RelUp.spec
#print axioms IU611.L.stackUp
#print axioms IU611.L.natDown
#print axioms IU611.L.pushesUp
#print axioms IU611.L.pushUnique
#print axioms IU611.L.pushDown
#print axioms IU611.L.Node.up
#print axioms IU611.L.Node.children
#print axioms IU611.L.natUp
#print axioms IU611.L.Atom.outer
#print axioms IU611.L.derivesOuter
#print axioms IU611.L.Corresponds
#print axioms IU611.L.correspondsDef
#print axioms IU611.L.Atom.inner
#print axioms IU611.L.derivesInner
#print axioms IU611.L.truthAgreement
#print axioms IU611.L.Agree
#print axioms IU611.L.Supports
#print axioms IU611.L.D.agree
#print axioms IU611.L.D.supports
#print axioms IU611.L.Agree.symm
#print axioms IU611.L.Agree.weaken
#print axioms IU611.L.agreeIff
#print axioms IU611.L.Agree.push
#print axioms IU611.L.commonNat
#print axioms IU611.L.Atom.support
#print axioms IU611.L.Supports.bind
#print axioms IU611.L.Derives.support
#print axioms IU611.L.updateStack
#print axioms IU611.L.innerStacks
#print axioms IU611.L.Slice.switch
#print axioms IU611.L.sliceEquiv
#print axioms IU611.L.Slice.up
#print axioms IU611.L.Defined.up
#print axioms IU611.L.Defined.down
#print axioms IU611.L.absoluteDef
#print axioms IU611.L.levelAgreement
#print axioms IU611.L.Natural
#print axioms IU611.L.idempotent
#print axioms IU611.L.naturalModel
#print axioms IU611.L.Invariant
#print axioms IU611.L.Tests
#print axioms IU611.L.Twin
#print axioms IU611.L.testsExist
#print axioms IU611.L.testEnumeration
#print axioms IU611.L.invariantTests
#print axioms IU611.L.Differs
#print axioms IU611.L.Distinction
#print axioms IU611.L.D.differs
#print axioms IU611.L.D.distinction
#print axioms IU611.L.Distinction.unique
#print axioms IU611.L.Separates.distinguish
#print axioms IU611.L.Separates.thin
#print axioms IU611.L.Separates.shorten
#print axioms IU611.L.RealImage.belowTheta
#print axioms IU611.L.Encode.unique
#print axioms IU611.L.Encode.ordinal
#print axioms IU611.L.Tag
#print axioms IU611.L.D.tag
#print axioms IU611.L.tagExists
#print axioms IU611.L.Tag.ord
#print axioms IU611.L.Tag.unique
#print axioms IU611.L.Tag.first
#print axioms IU611.L.Tag.second
#print axioms IU611.L.Tag.inj
#print axioms IU611.L.TaggedOD
#print axioms IU611.L.tagExact
#print axioms IU611.L.defectTagged
#print axioms IU611.L.Archive
#print axioms IU611.L.archiveExists
#print axioms IU611.L.Archive.unique
#print axioms IU611.L.wordExpress
#print axioms IU611.L.TreeParameter
#print axioms IU611.L.treeParameterExists
#print axioms IU611.L.TreeParameter.unique
#print axioms IU611.L.Accepts
#print axioms IU611.L.CodeFor.decoded
#print axioms IU611.L.borelOrdinalSet
#print axioms IU611.L.Digit
#print axioms IU611.L.Zip
#print axioms IU611.L.bitCases
#print axioms IU611.L.digitOutside
#print axioms IU611.L.Digit.unique
#print axioms IU611.L.Digit.inj
#print axioms IU611.L.D.zip
#print axioms IU611.L.zipExists
#print axioms IU611.L.Zip.inj
#print axioms IU611.L.RelationParameter
#print axioms IU611.L.relationParameter
#print axioms IU611.L.fullHolds
#print axioms IU611.L.VProbe
#print axioms IU611.L.D.vProbe
#print axioms IU611.L.vProbeMonoAux
#print axioms IU611.L.vProbeMono
#print axioms IU611.L.vProbeExists
#print axioms IU611.L.vProbeApply
#print axioms IU611.L.VBounds
#print axioms IU611.L.D.vBounds
#print axioms IU611.L.vBoundsMono
#print axioms IU611.L.vBoundsExists
#print axioms IU611.L.VBeyond
#print axioms IU611.L.VNext
#print axioms IU611.L.D.vBeyond
#print axioms IU611.L.D.vNextD
#print axioms IU611.L.vNextExists
#print axioms IU611.L.vClimb
#print axioms IU611.L.vLimit
#print axioms IU611.L.VClosed
#print axioms IU611.L.vStepRun
#print axioms IU611.L.vClosedExists
#print axioms IU611.L.VClosed.lim
#print axioms IU611.L.VClosed.finite
#print axioms IU611.L.VClosed.reflect
#print axioms IU611.L.Prepared
#print axioms IU611.L.preparedBase
#print axioms IU611.L.Prepared.cons
#print axioms IU611.L.Tail.unique
#print axioms IU611.L.coreEnv
#print axioms IU611.L.corePrepared
#print axioms IU611.L.exactEnv
#print axioms IU611.L.reflectOD
#print axioms IU611.L.Frame
#print axioms IU611.L.Frame.next
#print axioms IU611.L.Frame.fixed
#print axioms IU611.L.Var
#print axioms IU611.L.Pure
#print axioms IU611.L.Var.zero
#print axioms IU611.L.Var.one
#print axioms IU611.L.Var.two
#print axioms IU611.L.Var.omega
#print axioms IU611.L.Var.here
#print axioms IU611.L.Var.prev
#print axioms IU611.L.Pure.iff
#print axioms IU611.L.Pure.imp
#print axioms IU611.L.Pure.or
#print axioms IU611.L.Pure.and
#print axioms IU611.L.Pure.neg
#print axioms IU611.L.Pure.congr
#print axioms IU611.L.Pure.ex
#print axioms IU611.L.Pure.all
#print axioms IU611.L.Pure.eq
#print axioms IU611.L.Pure.mem
#print axioms IU611.L.Pure.sub
#print axioms IU611.L.Pure.ord
#print axioms IU611.L.Pure.succ
#print axioms IU611.L.Pure.op
#print axioms IU611.L.Pure.edge
#print axioms IU611.L.Pure.map
#print axioms IU611.L.Pure.graph
#print axioms IU611.L.Pure.applied
#print axioms IU611.L.Pure.peak
#print axioms IU611.L.Pure.prior
#print axioms IU611.L.Pure.box
#print axioms IU611.L.Pure.numbering
#print axioms IU611.L.Pure.encode
#print axioms IU611.L.Pure.termStep
#print axioms IU611.L.Pure.interpret
#print axioms IU611.L.Pure.tag
#print axioms IU611.L.Pure.zip
#print axioms IU611.L.Pure.fold
#print axioms IU611.L.Pure.archive
#print axioms IU611.L.Pure.treeParameter
#print axioms IU611.L.AcceptFormula
#print axioms IU611.L.Pure.evalClause
#print axioms IU611.L.Pure.accept
#print axioms IU611.L.CodeFor.formula
#print axioms IU611.L.realSetOD
#print axioms IU611.L.DescribesRelation
#print axioms IU611.L.AtRoot
#print axioms IU611.L.Pure.describesRelation
#print axioms IU611.L.Pure.atRoot
#print axioms IU611.L.describesRelation
#print axioms IU611.L.AtRoot.unique
#print axioms IU611.L.AtRoot.od
#print axioms IU611.L.membershipFold
#print axioms IU611.L.archiveReal
#print axioms IU611.L.realCollapseOD
#print axioms IU611.L.RealImage.union
#print axioms IU611.L.imageSingleton
#print axioms IU611.L.allHCTrans
#print axioms IU611.L.tcHC
#print axioms IU611.L.familyEnvelope
#print axioms IU611.L.pairEnvelope
#print axioms IU611.L.squareEnvelope
#print axioms IU611.L.patternGraphOD
#print axioms IU611.L.injectionOD
#print axioms IU611.L.Pure.vLaw
#print axioms IU611.L.Pure.vStage
#print axioms IU611.L.Pure.stacks
#print axioms IU611.L.Pure.pushes
#print axioms IU611.L.Pure.node
#print axioms IU611.L.Pure.atom
#print axioms IU611.L.Pure.impl
#print axioms IU611.L.Pure.forallN
#print axioms IU611.L.Pure.step
#print axioms IU611.L.Pure.derives
#print axioms IU611.L.Pure.ordList
#print axioms IU611.L.Pure.tail
#print axioms IU611.L.Pure.realizes
#print axioms IU611.L.Pure.definesAt
#print axioms IU611.L.Pure.evalOD
#print axioms IU611.L.moreEnv
#print axioms IU611.L.Frame.more
#print axioms IU611.L.reflectWithOrdinal
#print axioms IU611.L.replaceTag
#print axioms IU611.L.Pure.tc
#print axioms IU611.L.RelativeOD.invert
#print axioms IU611.L.RelativeOD.closure
#print axioms IU611.L.rootTag
#print axioms IU611.L.relationOD
#print axioms IU611.L.PatternData
#print axioms IU611.L.CountableException
#print axioms IU611.L.PatternData.atRoot
#print axioms IU611.L.PatternData.assignment
#print axioms IU611.L.Kernel.patternData
#print axioms IU611.L.Indistinguishable
#print axioms IU611.L.PatternException
#print axioms IU611.L.Kernel.obstructions
#print axioms IU611.L.failedImplication
#print axioms IU611.L.InnerObstruction
#print axioms IU611.L.counterexampleAnalysis
#print axioms IU611.L.languageObstructions
#print axioms IU611.Native.order_spec_exists
#print axioms IU611.Native.order_to_original
#print axioms IU611.Native.order_spec_well_orders
#print axioms IU611.Native.literal_simultaneous_of_ordinal_decoder
#print axioms IU611.qhc_verified
#print axioms IU611.F.adPlusH
#print axioms IU611.F.statementH
#print axioms IU611.L.sharpHC
#print axioms IU611.Inclusion.noInjectionDown
#print axioms IU611.Inclusion.assignmentUp
