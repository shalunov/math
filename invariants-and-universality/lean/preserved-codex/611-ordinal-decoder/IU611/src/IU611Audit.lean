import IU611Scope

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open IU16410 IU611

universe u

#check (@IU611.qhc_verified : ∀ {M : Sets.{u}} [_z : ZF M], AD M →
  ∃ c q w, Cantor M c ∧ IU611.Quotient M c q ∧ IsW M w ∧ SubHC M w ∧
    ¬ M.AtMost q w ∧ Simultaneous M w ∧ M.AtMost w w ∧
    ∀ s, SubHC M s → (Simultaneous M s → M.AtMost s w) ∧
      (M.AtMost s w → ¬ M.AtMost q s))
#check (@IU611.qhc_verified_in_language : ∀ {M : Sets.{u}} [_z : ZF M],
  Formula.holds M.mem (F.params M) F.positiveDeterminacy →
  ∃ c q w, Cantor M c ∧ IU611.Quotient M c q ∧ IsW M w ∧ SubHC M w ∧
    ¬ M.AtMost q w ∧ Simultaneous M w ∧ M.AtMost w w ∧
    ∀ s, SubHC M s → (Simultaneous M s → M.AtMost s w) ∧
      (M.AtMost s w → ¬ M.AtMost q s))
#check (@IU611.noInjectionPower : ∀ {M : Sets.{u}} [_z : ZF M]
    {c d q : M.obj}, AD M → Cantor M c → IU611.Quotient M c q →
      M.Ordinal d → ¬ M.AtMost q (M.power d))
#check @IU611.qhc_two_to_three
#check @IU611.qhc_three_to_one
#check @IU611.qhc_sharpness
#check @IU611.canonicalPair
#check @IU611.codeGraph
#check @IU611.recover
#check @IU611.Inclusion.noInjectionDown
#check @IU611.Inclusion.assignmentUp
#check @IU611.Inclusion.fullOfSurjection
#check @IU611.F.adPlusH
#check @IU611.F.statementH
#check @IU611.evaluationUnique

#print IU611.ZF
#print IU611.QHC
#print IU611.AD
#print IU611.Causal
#print IU611.ADPlus
#print IU611.OrdinalAD
#print IU611.DCR
#print IU611.InfinityBorel
#print IU611.Simultaneous
#print IU611.HC
#print IU611.TC
#print IU611.Cantor
#print IU611.Quotient
#print IU611.IsW
#print IU611.E0
#print IU611.WellOrder
#print IU611.qhc_verified
#print IU611.qhc_verified_in_language

#print axioms IU611.ZF
#print axioms IU611.GraphOn
#print axioms IU611.Square
#print axioms IU611.WellOrder
#print axioms IU611.TC
#print axioms IU611.HC
#print axioms IU611.SubHC
#print axioms IU611.Simultaneous
#print axioms IU611.IsW
#print axioms IU611.Cantor
#print axioms IU611.E0
#print axioms IU611.Orbit
#print axioms IU611.Quotient
#print axioms IU611.Baire
#print axioms IU611.Word
#print axioms IU611.Through
#print axioms IU611.Turn
#print axioms IU611.Positions
#print axioms IU611.Follows
#print axioms IU611.Wins
#print axioms IU611.Determined
#print axioms IU611.Space
#print axioms IU611.Causal
#print axioms IU611.AD
#print axioms IU611.DCR
#print axioms IU611.IsTheta
#print axioms IU611.ContinuousReadout
#print axioms IU611.OrdinalAD
#print axioms IU611.Child
#print axioms IU611.SyntaxTree
#print axioms IU611.Evaluation
#print axioms IU611.InfinityBorel
#print axioms IU611.ADPlus
#print axioms IU611.QHC
#print axioms IU611.single
#print axioms IU611.orderedMem
#print axioms IU611.both
#print axioms IU611.either
#print axioms IU611.orderedEq
#print axioms IU611.val
#print axioms IU611.graph
#print axioms IU611.F.neg
#print axioms IU611.F.conj
#print axioms IU611.F.disj
#print axioms IU611.F.iffP
#print axioms IU611.F.ex
#print axioms IU611.F.eqH
#print axioms IU611.F.memH
#print axioms IU611.F.impH
#print axioms IU611.F.allH
#print axioms IU611.F.negH
#print axioms IU611.F.conjH
#print axioms IU611.F.disjH
#print axioms IU611.F.iffH
#print axioms IU611.F.exH
#print axioms IU611.F.sub
#print axioms IU611.F.pair
#print axioms IU611.F.op
#print axioms IU611.F.edge
#print axioms IU611.F.rel
#print axioms IU611.F.func
#print axioms IU611.F.inj
#print axioms IU611.F.le
#print axioms IU611.F.subH
#print axioms IU611.F.pairH
#print axioms IU611.F.opH
#print axioms IU611.F.edgeH
#print axioms IU611.F.funcH
#print axioms IU611.F.leH
#print axioms IU611.F.tailEq
#print axioms IU611.F.orbit
#print axioms IU611.F.orbitH
#print axioms IU611.env
#print axioms IU611.makeW
#print axioms IU611.joinMem
#print axioms IU611.rect
#print axioms IU611.rectMem
#print axioms IU611.powerMaps
#print axioms IU611.setsExist
#print axioms IU611.DefRel
#print axioms IU611.F.liftRen
#print axioms IU611.F.ren
#print axioms IU611.F.renH
#print axioms IU611.makeGraph
#print axioms IU611.subRefl
#print axioms IU611.subsetTrans
#print axioms IU611.subExt
#print axioms IU611.succMem
#print axioms IU611.irreflexive
#print axioms IU611.succTrans
#print axioms IU611.succOrdinal
#print axioms IU611.F.trans
#print axioms IU611.F.ord
#print axioms IU611.F.transH
#print axioms IU611.F.ordH
#print axioms IU611.emptyOrdinal
#print axioms IU611.natOrdinal
#print axioms IU611.omegaTrans
#print axioms IU611.ordinalSub
#print axioms IU611.ordinalCompare
#print axioms IU611.omegaOrdinal
#print axioms IU611.e0Refl
#print axioms IU611.e0Symm
#print axioms IU611.e0Trans
#print axioms IU611.orbitExists
#print axioms IU611.orbitEq
#print axioms IU611.projection
#print axioms IU611.identity
#print axioms IU611.subsetInj
#print axioms IU611.compose
#print axioms IU611.atMostTrans
#print axioms IU611.descend
#print axioms IU611.injectionIff
#print axioms IU611.get
#print axioms IU611.getMap
#print axioms IU611.F.blank
#print axioms IU611.F.next
#print axioms IU611.F.output
#print axioms IU611.F.getAt
#print axioms IU611.F.blankH
#print axioms IU611.F.nextH
#print axioms IU611.F.getH
#print axioms IU611.T
#print axioms IU611.T.eval
#print axioms IU611.T.denotes
#print axioms IU611.T.denotesH
#print axioms IU611.T.mem
#print axioms IU611.T.eq
#print axioms IU611.T.memH
#print axioms IU611.T.eqH
#print axioms IU611.T.numH
#print axioms IU611.DefPred
#print axioms IU611.minimal
#print axioms IU611.induct
#print axioms IU611.pred
#print axioms IU611.leSucc
#print axioms IU611.zeroSmall
#print axioms IU611.Agree
#print axioms IU611.Strict
#print axioms IU611.agreeSub
#print axioms IU611.getVal
#print axioms IU611.natVal
#print axioms IU611.streamEq
#print axioms IU611.zeroStream
#print axioms IU611.approx
#print axioms IU611.approxH
#print axioms IU611.fixedPoint
#print axioms IU611.succEq
#print axioms IU611.nonzero
#print axioms IU611.tailB
#print axioms IU611.consB
#print axioms IU611.causalAt
#print axioms IU611.fixedBy
#print axioms IU611.pairFirst
#print axioms IU611.pairSecond
#print axioms IU611.Left
#print axioms IU611.Right
#print axioms IU611.Legal
#print axioms IU611.FirstWins
#print axioms IU611.firstDual
#print axioms IU611.firstAgreement
#print axioms IU611.secondAgreement
#print axioms IU611.payoffSet
#print axioms IU611.race
#print axioms IU611.Hit
#print axioms IU611.Codes
#print axioms IU611.hitF
#print axioms IU611.codesF
#print axioms IU611.rangeCode
#print axioms IU611.rangeAgreement
#print axioms IU611.tailHit
#print axioms IU611.disjointRanges
#print axioms IU611.rangeApart
#print axioms IU611.Lex
#print axioms IU611.asymmetric
#print axioms IU611.compareLex
#print axioms IU611.Test
#print axioms IU611.testDef
#print axioms IU611.readTest
#print axioms IU611.noInjectionPower
#print axioms IU611.omegaOneOrdinal
#print axioms IU611.noInjectionW
#print axioms IU611.qhc_three_to_one
#print axioms IU611.Lower
#print axioms IU611.closure
#print axioms IU611.ByOrdinal
#print axioms IU611.Ordinals
#print axioms IU611.memberOrd
#print axioms IU611.lowerOrd
#print axioms IU611.lowerSub
#print axioms IU611.notLower
#print axioms IU611.closureMem
#print axioms IU611.closureTC
#print axioms IU611.ordinalOrder
#print axioms IU611.F.lower
#print axioms IU611.F.inOrder
#print axioms IU611.F.inOrderH
#print axioms IU611.orderFamily
#print axioms IU611.wAttains
#print axioms IU611.RecSeq
#print axioms IU611.trajectories
#print axioms IU611.doubling
#print axioms IU611.PairNat
#print axioms IU611.separatedDouble
#print axioms IU611.pairNatExists
#print axioms IU611.binarySet
#print axioms IU611.constantStreams
#print axioms IU611.countableChoice
#print axioms IU611.Mark
#print axioms IU611.Records
#print axioms IU611.F.injMap
#print axioms IU611.F.injMapH
#print axioms IU611.F.marked
#print axioms IU611.F.markedH
#print axioms IU611.F.records
#print axioms IU611.recordExists
#print axioms IU611.getInj
#print axioms IU611.recordTransfer
#print axioms IU611.recordsUnique
#print axioms IU611.selectedRecords
#print axioms IU611.leastLabel
#print axioms IU611.Label
#print axioms IU611.defLabel
#print axioms IU611.labelUnique
#print axioms IU611.countableClosure
#print axioms IU611.wSubHC
#print axioms IU611.qhc_sharpness
#print axioms IU611.Down
#print axioms IU611.Ranked
#print axioms IU611.Image
#print axioms IU611.Segment
#print axioms IU611.Possible
#print axioms IU611.F.down
#print axioms IU611.F.ranked
#print axioms IU611.F.image
#print axioms IU611.F.downH
#print axioms IU611.F.imageH
#print axioms IU611.possibleDef
#print axioms IU611.fullDown
#print axioms IU611.segmentExists
#print axioms IU611.downSegment
#print axioms IU611.rankCompatible
#print axioms IU611.rankInj
#print axioms IU611.rankImage
#print axioms IU611.maximalRank
#print axioms IU611.extendRank
#print axioms IU611.rankExists
#print axioms IU611.countableRank
#print axioms IU611.Key
#print axioms IU611.PairDomain
#print axioms IU611.Lt3
#print axioms IU611.Before
#print axioms IU611.PairOrder
#print axioms IU611.F.key
#print axioms IU611.F.keyH
#print axioms IU611.keyExists
#print axioms IU611.keyUnique
#print axioms IU611.orderExists
#print axioms IU611.orderAt
#print axioms IU611.ordLt
#print axioms IU611.keyMinimal
#print axioms IU611.maxLexWellOrder
#print axioms IU611.countableSucc
#print axioms IU611.countableSquare
#print axioms IU611.coords
#print axioms IU611.pairOrderRank
#print axioms IU611.PairOrd
#print axioms IU611.CanonicalPair
#print axioms IU611.canonicalPair
#print axioms IU611.Entry
#print axioms IU611.Code
#print axioms IU611.Assigned
#print axioms IU611.F.tc
#print axioms IU611.F.tcH
#print axioms IU611.F.entry
#print axioms IU611.assignedDef
#print axioms IU611.natBelow
#print axioms IU611.tags
#print axioms IU611.entryBelow
#print axioms IU611.codeCountable
#print axioms IU611.codeExists
#print axioms IU611.differentTags
#print axioms IU611.readRoot
#print axioms IU611.readEdge
#print axioms IU611.recover
#print axioms IU611.tcUnique
#print axioms IU611.assignedUnique
#print axioms IU611.codeGraph
#print axioms IU611.qhc_two_to_three
#print axioms IU611.F.square
#print axioms IU611.F.squareH
#print axioms IU611.F.streamSpace
#print axioms IU611.F.streamH
#print axioms IU611.F.causal
#print axioms IU611.F.causalH
#print axioms IU611.F.gameClause
#print axioms IU611.F.gameAD
#print axioms IU611.F.gameH
#print axioms IU611.F.hasRange
#print axioms IU611.F.getGraph
#print axioms IU611.F.graphOn
#print axioms IU611.F.graphOnH
#print axioms IU611.F.turn
#print axioms IU611.F.turnH
#print axioms IU611.F.positions
#print axioms IU611.F.posH
#print axioms IU611.F.follows
#print axioms IU611.F.followsH
#print axioms IU611.F.wins
#print axioms IU611.F.winsH
#print axioms IU611.F.pullbackGame
#print axioms IU611.F.pullbackH
#print axioms IU611.F.onto
#print axioms IU611.F.ontoMap
#print axioms IU611.F.ontoMapH
#print axioms IU611.F.theta
#print axioms IU611.F.thetaH
#print axioms IU611.F.continuous
#print axioms IU611.F.continuousH
#print axioms IU611.F.reals
#print axioms IU611.F.ordinalClause
#print axioms IU611.F.params
#print axioms IU611.F.ordinalH
#print axioms IU611.F.dcClause
#print axioms IU611.F.dcH
#print axioms IU611.F.word
#print axioms IU611.F.child
#print axioms IU611.F.wordH
#print axioms IU611.F.childH
#print axioms IU611.F.syntaxClause
#print axioms IU611.F.treeEnv
#print axioms IU611.F.syntaxH
#print axioms IU611.F.evaluationClause
#print axioms IU611.F.evaluationH
#print axioms IU611.F.borelClause
#print axioms IU611.F.borelH
#print axioms IU611.F.positiveDeterminacy
#print axioms IU611.F.adPlusH
#print axioms IU611.evaluationUnique
#print axioms IU611.F.wellOrder
#print axioms IU611.F.wellOrderH
#print axioms IU611.F.simultaneous
#print axioms IU611.F.simultaneousH
#print axioms IU611.F.subHC
#print axioms IU611.F.subHCH
#print axioms IU611.F.quotientF
#print axioms IU611.F.quotientH
#print axioms IU611.F.qhcParams
#print axioms IU611.F.qhc
#print axioms IU611.F.statementH
#print axioms IU611.Inclusion
#print axioms IU611.Inclusion.Full
#print axioms IU611.Inclusion.mem
#print axioms IU611.Inclusion.sub
#print axioms IU611.Inclusion.trans
#print axioms IU611.Inclusion.empty
#print axioms IU611.Inclusion.pair
#print axioms IU611.Inclusion.ordered
#print axioms IU611.Inclusion.edge
#print axioms IU611.Inclusion.evaluate
#print axioms IU611.Inclusion.graphUp
#print axioms IU611.Inclusion.mapUp
#print axioms IU611.Inclusion.mapDown
#print axioms IU611.Inclusion.atMostUp
#print axioms IU611.Inclusion.fullOfInjection
#print axioms IU611.Inclusion.succ
#print axioms IU611.Inclusion.ordinal
#print axioms IU611.Inclusion.inductiveIff
#print axioms IU611.Inclusion.omega
#print axioms IU611.Inclusion.tcUp
#print axioms IU611.Inclusion.woUp
#print axioms IU611.Inclusion.subHCUp
#print axioms IU611.Inclusion.simultaneousUp
#print axioms IU611.Inclusion.fullOfSurjection
#print axioms IU611.Inclusion.fullOmega
#print axioms IU611.Inclusion.eventual
#print axioms IU611.Inclusion.orbitUp
#print axioms IU611.Inclusion.quotientUp
#print axioms IU611.Inclusion.noInjectionDown
#print axioms IU611.Inclusion.assignmentUp
#print axioms IU611.qhc_verified
#print axioms IU611.qhc_verified_in_language
