import IU611MartinResult

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
open IU16410 IU611 IU611.L IU611.Martin
universe u

#check (@IU611.Martin.countableMeet : ∀ {M : Sets.{u}} [_z : ZF M],
  AD M → ∀ {U : M.obj → M.obj → Prop}, DefRel M U →
    (∀ i, M.mem i M.omega → Large M (U i)) → Large M (fun a => ∀ i, M.mem i M.omega → U i a))
#check (@IU611.Martin.noDescending : ∀ {M : Sets.{u}} [_z : ZF M] {d s : M.obj},
  AD M → Degrees M d → GraphOn M s M.omega →
  (∀ n, M.mem n M.omega → Rep M d (M.app s n)) →
  (∀ n, M.mem n M.omega → Below M (M.app s (M.succ n)) (M.app s n)) → False)
#check (@IU611.Martin.representedQuotient : ∀ {M : Sets.{u}} [_z : ZF M] {a c d p : M.obj},
  AD M → DCR M → Cantor M c → Degrees M d → Family M d p → M.sub a p →
    RealImage M c a → ∃ t g, ClassIndex M p a t g)
#check (@IU611.Martin.chosenIndex : ∀ {M : Sets.{u}} [_z : ZF M] {c d : M.obj},
  AD M → DCR M → Cantor M c → Degrees M d → ∀ r u,
  ∃ a k p t g, Selected M c r u d a ∧ RealImage M c a ∧
    ProductOf M d k p ∧ M.sub a p ∧ ClassIndex M p a t g ∧
    RealImage M c t ∧ ∀ θ, IsTheta M c θ → M.mem t θ)
#check (@IU611.Martin.caseITransfer : ∀ {M : Sets.{u}} [_z : ZF M] {c p r s u : M.obj},
  ADPlus M → Cantor M c → Kernel M c p r → M.Map p c s → M.Onto p c s →
    SubHC M s → CaseI M c r u →
    ∃ d f b w, Separates M c r d f ∧ RealImage M c d ∧
      (∀ θ, IsTheta M c θ → M.mem d θ) ∧ PatternData M c p s d f b w ∧
      ∃ a, CoveredPart M s b w a ∧ Simultaneous M a ∧
        (a = s ∨ CountableException M s b w))
#check (@IU611.Martin.codedAlternative : ∀ {M : Sets.{u}} [_z : ZF M] {c r : M.obj},
  ADPlus M → Cantor M c → EquivalenceOn M c r →
    (∃ t v, Separates M c r t v ∧ RealImage M c t ∧
      ∀ θ, IsTheta M c θ → M.mem t θ) ∨ CodedFailure M c r)
#check (@IU611.Martin.languageResult : ∀ {M : Sets.{u}} [_z : ZF M],
  Formula.holds M.mem (F.params M) F.positiveDeterminacy →
  ¬ Formula.holds M.mem (F.qhcParams M) F.qhc →
  ∃ C Q S, Cantor M C ∧ IU611.Quotient M C Q ∧ SubHC M S ∧ ¬ M.AtMost Q S ∧
    ¬ Simultaneous M S ∧
    ∃ T, ∃ ht : TC M (M.power C) T,
      let N := model ht.2.1
      let j := inc ht.2.1
      ∃ _z : ZF N, ∃ c q s, j.up c = C ∧ j.up q = Q ∧ j.up s = S ∧
        MartinObstruction N c q s)
#check @IU611.L.languageObstructions
#check @IU611.L.Kernel.noReduction
#check @IU611.L.Kernel.pattern
#check @IU611.L.Kernel.patternData
#check @IU611.L.PatternData.assignment
#check @IU611.L.testEnumeration
#check @IU611.L.ordinalDecoding
#check @IU611.Native.literal_simultaneous_of_ordinal_decoder
#check @IU611.qhc_verified
#check @IU611.F.adPlusH
#check @IU611.F.statementH
#check @IU611.L.sharpHC
#check @IU611.Inclusion.noInjectionDown
#check @IU611.Inclusion.assignmentUp
#check @IU823FO.finite_execution
#check @IU823FO.join_l
#check @IU823FO.join_r
#check @IU611.Martin.joinedBound
#check @IU611.Martin.dichotomy
#check @IU611.Martin.compare
#check @IU611.Martin.descending
#check @IU611.Martin.reachedWF
#check @IU611.Martin.orderCollapse
#check @IU611.Martin.selectedSeparates
#check @IU611.Martin.packetDown
#check @IU611.Martin.localPair
#check @IU611.Martin.localGraph
#check @IU611.Martin.evaluationExists
#check @IU611.Martin.ReadsGraph.restrict
#print IU611.Martin.Degrees
#print IU611.Martin.Large
#print IU611.Martin.Same
#print IU611.Martin.Below
#print IU611.Martin.Projection
#print IU611.Martin.ClassIndex
#print IU611.Martin.Index
#print IU611.Martin.Seed
#print IU611.Martin.LocalAt
#print IU611.Martin.Test
#print IU611.Martin.Selected
#print IU611.Martin.CaseI
#print IU611.Martin.ReadsGraph
#print IU611.Martin.CodedFailure
#print IU611.Martin.LocalPair
#print IU611.Martin.MartinObstruction
#print axioms IU611.Martin.machine
#print axioms IU611.Martin.Tape
#print axioms IU611.Martin.Num
#print axioms IU611.Martin.ctx
#print axioms IU611.Martin.listEnv
#print axioms IU611.Martin.translate
#print axioms IU611.Martin.read_eq
#print axioms IU611.Martin.graphOfMap
#print axioms IU611.Martin.mapOfGraph
#print axioms IU611.Martin.real
#print axioms IU611.Martin.represents
#print axioms IU611.Martin.Deg
#print axioms IU611.Martin.Le
#print axioms IU611.Martin.degD
#print axioms IU611.Martin.leD
#print axioms IU611.Martin.graphApp
#print axioms IU611.Martin.readWord
#print axioms IU611.Martin.wordInside
#print axioms IU611.Martin.wordVar
#print axioms IU611.Martin.response
#print axioms IU611.Martin.responseInside
#print axioms IU611.Martin.tapeGraph
#print axioms IU611.Martin.causalResponse
#print axioms IU611.Martin.rows
#print axioms IU611.Martin.rowInside
#print axioms IU611.Martin.joinedBound
#print axioms IU611.Martin.Degrees
#print axioms IU611.Martin.degreesExist
#print axioms IU611.Martin.Degrees.mem
#print axioms IU611.Martin.Large
#print axioms IU611.Martin.BaseAt
#print axioms IU611.Martin.baseAtIff
#print axioms IU611.Martin.largeIff
#print axioms IU611.Martin.Large.mp
#print axioms IU611.Martin.Large.meet
#print axioms IU611.Martin.Large.point
#print axioms IU611.Martin.Large.exclusive
#print axioms IU611.Martin.everywhere
#print axioms IU611.Martin.JoinDegree
#print axioms IU611.Martin.joinDegreeIff
#print axioms IU611.Martin.dichotomy
#print axioms IU611.Martin.countableMeet
#print axioms IU611.Martin.Rep
#print axioms IU611.Martin.repOfMap
#print axioms IU611.Martin.Coincide
#print axioms IU611.Martin.PriorAt
#print axioms IU611.Martin.Same
#print axioms IU611.Martin.Below
#print axioms IU611.Martin.sameD
#print axioms IU611.Martin.belowD
#print axioms IU611.Martin.coincidence
#print axioms IU611.Martin.earlier
#print axioms IU611.Martin.compare
#print axioms IU611.Martin.Same.refl
#print axioms IU611.Martin.Same.symm
#print axioms IU611.Martin.Same.trans
#print axioms IU611.Martin.Below.swap
#print axioms IU611.Martin.Below.trans
#print axioms IU611.Martin.belowIrrefl
#print axioms IU611.Martin.noDescending
#print axioms IU611.Martin.Family
#print axioms IU611.Martin.Minimum
#print axioms IU611.Martin.descending
#print axioms IU611.Martin.minimumOfRealImage
#print axioms IU611.Martin.ProductOf
#print axioms IU611.Martin.productOf
#print axioms IU611.Martin.ProductOf.family
#print axioms IU611.Martin.Family.sub
#print axioms IU611.Martin.ClassOf
#print axioms IU611.Martin.Projection
#print axioms IU611.Martin.Earlier
#print axioms IU611.Martin.OrderOn
#print axioms IU611.Martin.classExists
#print axioms IU611.Martin.project
#print axioms IU611.Martin.Projection.eq
#print axioms IU611.Martin.Projection.lt
#print axioms IU611.Martin.StrictTotal
#print axioms IU611.Martin.linear
#print axioms IU611.Martin.Reached
#print axioms IU611.Martin.reachedExists
#print axioms IU611.Martin.Reached.sub
#print axioms IU611.Martin.reachedWF
#print axioms IU611.Martin.orderCollapse
#print axioms IU611.Martin.restrictOrder
#print axioms IU611.Martin.Index
#print axioms IU611.Martin.ClassIndex
#print axioms IU611.Martin.representedQuotient
#print axioms IU611.Martin.numberingIff
#print axioms IU611.Martin.Uniform.uPeak
#print axioms IU611.Martin.Uniform.uPeakH
#print axioms IU611.Martin.Uniform.uLt3
#print axioms IU611.Martin.Uniform.uLt3H
#print axioms IU611.Martin.Uniform.uPrior
#print axioms IU611.Martin.Uniform.uPriorH
#print axioms IU611.Martin.Uniform.uBox
#print axioms IU611.Martin.Uniform.uBoxH
#print axioms IU611.Martin.Uniform.uNumbering
#print axioms IU611.Martin.Uniform.uNumberingH
#print axioms IU611.Martin.Uniform.uAddress
#print axioms IU611.Martin.Uniform.uAddressH
#print axioms IU611.Martin.Uniform.uEncode
#print axioms IU611.Martin.Uniform.uEncodeH
#print axioms IU611.Martin.Uniform.uAdd
#print axioms IU611.Martin.Uniform.uAddH
#print axioms IU611.Martin.Uniform.uTermStep
#print axioms IU611.Martin.Uniform.uTermStepH
#print axioms IU611.Martin.Uniform.uStable
#print axioms IU611.Martin.Uniform.uStableH
#print axioms IU611.Martin.Uniform.uInterpret
#print axioms IU611.Martin.Uniform.uInterpretH
#print axioms IU611.Martin.Uniform.uVLaw
#print axioms IU611.Martin.Uniform.uVLawH
#print axioms IU611.Martin.Uniform.uVStage
#print axioms IU611.Martin.Uniform.uVStageH
#print axioms IU611.Martin.Uniform.uStacks
#print axioms IU611.Martin.Uniform.uStacksH
#print axioms IU611.Martin.Uniform.uPushes
#print axioms IU611.Martin.Uniform.uPushesH
#print axioms IU611.Martin.Uniform.uNode
#print axioms IU611.Martin.Uniform.uNodeH
#print axioms IU611.Martin.Uniform.uAtom
#print axioms IU611.Martin.Uniform.uAtomH
#print axioms IU611.Martin.Uniform.uImpl
#print axioms IU611.Martin.Uniform.uImplH
#print axioms IU611.Martin.Uniform.uForallN
#print axioms IU611.Martin.Uniform.uForallNH
#print axioms IU611.Martin.Uniform.uStep
#print axioms IU611.Martin.Uniform.uStepH
#print axioms IU611.Martin.Uniform.uClosedIn
#print axioms IU611.Martin.Uniform.uClosedInH
#print axioms IU611.Martin.Uniform.uDerives
#print axioms IU611.Martin.Uniform.uDerivesH
#print axioms IU611.Martin.Uniform.uOrdList
#print axioms IU611.Martin.Uniform.uOrdListH
#print axioms IU611.Martin.Uniform.uTail
#print axioms IU611.Martin.Uniform.uTailH
#print axioms IU611.Martin.Uniform.uRealizes
#print axioms IU611.Martin.Uniform.uRealizesH
#print axioms IU611.Martin.Uniform.uDefinesAt
#print axioms IU611.Martin.Uniform.uDefinesAtH
#print axioms IU611.Martin.Uniform.uDescription
#print axioms IU611.Martin.Uniform.uDescriptionH
#print axioms IU611.Martin.Uniform.uEvalOD
#print axioms IU611.Martin.Uniform.uEvalODH
#print axioms IU611.Martin.reading
#print axioms IU611.Martin.formula
#print axioms IU611.Martin.LocalAt
#print axioms IU611.Martin.localD
#print axioms IU611.Martin.localAtIff
#print axioms IU611.Martin.localUnique
#print axioms IU611.Martin.Seed
#print axioms IU611.Martin.seedD
#print axioms IU611.Martin.Seed.param
#print axioms IU611.Martin.Seed.degree
#print axioms IU611.Martin.LocalInvariant
#print axioms IU611.Martin.Test
#print axioms IU611.Martin.testD
#print axioms IU611.Martin.Test.unique
#print axioms IU611.Martin.Test.agree
#print axioms IU611.Martin.bitMem
#print axioms IU611.Martin.fourTapes
#print axioms IU611.Martin.lowerTape
#print axioms IU611.Martin.fromTape
#print axioms IU611.Martin.Present
#print axioms IU611.Martin.present
#print axioms IU611.Martin.Splits
#print axioms IU611.Martin.Available
#print axioms IU611.Martin.First
#print axioms IU611.Martin.splitD
#print axioms IU611.Martin.firstD
#print axioms IU611.Martin.Splits.ord
#print axioms IU611.Martin.First.ord
#print axioms IU611.Martin.First.unique
#print axioms IU611.Martin.firstExists
#print axioms IU611.Martin.Selector
#print axioms IU611.Martin.selectorD
#print axioms IU611.Martin.Selector.rep
#print axioms IU611.Martin.selectorExists
#print axioms IU611.Martin.Selector.unique
#print axioms IU611.Martin.Selected
#print axioms IU611.Martin.selectedExists
#print axioms IU611.Martin.Selected.family
#print axioms IU611.Martin.familyBound
#print axioms IU611.Martin.ClassIndex.index
#print axioms IU611.Martin.chosenIndex
#print axioms IU611.Martin.Included
#print axioms IU611.Martin.Recognized
#print axioms IU611.Martin.includedD
#print axioms IU611.Martin.recognizedD
#print axioms IU611.Martin.changeRep
#print axioms IU611.Martin.invariant
#print axioms IU611.Martin.checkAt
#print axioms IU611.Martin.splitOnCone
#print axioms IU611.Martin.differs
#print axioms IU611.Martin.Aggregate
#print axioms IU611.Martin.aggD
#print axioms IU611.Martin.aggregateExists
#print axioms IU611.Martin.Aggregate.unique
#print axioms IU611.Martin.aggregateList
#print axioms IU611.Martin.LocalSuccess
#print axioms IU611.Martin.selectedSeparates
#print axioms IU611.Martin.Blind
#print axioms IU611.Martin.Failure
#print axioms IU611.Martin.alternative
#print axioms IU611.Martin.noLocalTest
#print axioms IU611.Martin.CaseI
#print axioms IU611.Martin.caseI
#print axioms IU611.Martin.strengthen
#print axioms IU611.Martin.sameKernel
#print axioms IU611.Martin.peakUp
#print axioms IU611.Martin.boxUp
#print axioms IU611.Martin.priorIff
#print axioms IU611.Martin.numberingUp
#print axioms IU611.Martin.encodeUp
#print axioms IU611.Martin.digitsOrd
#print axioms IU611.Martin.encodeDown
#print axioms IU611.Martin.addInner
#print axioms IU611.Martin.interpretDown
#print axioms IU611.Martin.ExactArchive
#print axioms IU611.Martin.exactArchive
#print axioms IU611.Martin.archiveInside
#print axioms IU611.Martin.untag
#print axioms IU611.Martin.tagsInside
#print axioms IU611.Martin.Packet
#print axioms IU611.Martin.packetOfTree
#print axioms IU611.Martin.Packet.tree
#print axioms IU611.Martin.Packet.inside
#print axioms IU611.Martin.RuleAt
#print axioms IU611.Martin.Part
#print axioms IU611.Martin.partD
#print axioms IU611.Martin.sameRule
#print axioms IU611.Martin.Part.agree
#print axioms IU611.Martin.Part.extend
#print axioms IU611.Martin.evaluationExists
#print axioms IU611.Martin.graphBack
#print axioms IU611.Martin.evaluationUp
#print axioms IU611.Martin.digitUp
#print axioms IU611.Martin.zipUp
#print axioms IU611.Martin.ReadsGraph
#print axioms IU611.Martin.codedRelation
#print axioms IU611.Martin.ReadsGraph.correct
#print axioms IU611.Martin.treeGraph
#print axioms IU611.Martin.Restricts
#print axioms IU611.Martin.cantorIff
#print axioms IU611.Martin.localGraph
#print axioms IU611.Martin.ordinalsDown
#print axioms IU611.Martin.tagDown
#print axioms IU611.Martin.archiveDown
#print axioms IU611.Martin.packetDown
#print axioms IU611.Martin.formulaRead
#print axioms IU611.Martin.ReadsGraph.defines
#print axioms IU611.Martin.ReadsGraph.restrict
#print axioms IU611.Martin.Restricts.equiv
#print axioms IU611.Martin.invariantUp
#print axioms IU611.Martin.LocalPair
#print axioms IU611.Martin.localPair
#print axioms IU611.Martin.caseITransfer
#print axioms IU611.Martin.CodedFailure
#print axioms IU611.Martin.codedAlternative
#print axioms IU611.Martin.MartinObstruction
#print axioms IU611.Martin.sharpen
#print axioms IU611.Martin.languageResult
#print axioms IU611.L.languageObstructions
#print axioms IU611.L.Kernel.noReduction
#print axioms IU611.L.Kernel.pattern
#print axioms IU611.L.Kernel.patternData
#print axioms IU611.L.PatternData.assignment
#print axioms IU611.L.testEnumeration
#print axioms IU611.L.ordinalDecoding
#print axioms IU611.Native.literal_simultaneous_of_ordinal_decoder
#print axioms IU611.qhc_verified
#print axioms IU611.F.adPlusH
#print axioms IU611.F.statementH
#print axioms IU611.L.sharpHC
#print axioms IU611.Inclusion.noInjectionDown
#print axioms IU611.Inclusion.assignmentUp
#print axioms IU823FO.finite_execution
#print axioms IU823FO.join_l
#print axioms IU823FO.join_r
