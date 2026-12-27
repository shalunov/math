import IU611Progress

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
open IU16410 IU611 IU611.L IU611.Martin IU611.Hjorth
universe u

#check (@degreeUp : ∀ {M N : Sets.{u}} [_z : ZF M] [_zn : ZF N] (J : Inclusion N M) (a : Tape N),
  J.up (IU823FO.degree a) = IU823FO.degree (liftTape J a))
#check (@degreeHierarchy : ∀ {M : Sets.{u}} [_z : ZF M] {t v u : M.obj} {a : Tape M},
  Ordinals M u → Seed M u (IU823FO.degree a) t → Seed M u a.v v → Inner M t = Inner M v)
#check (@localOD : ∀ {M : Sets.{u}} [_z : ZF M] {t x u : M.obj} {a : Tape M},
  Ordinals M u → Seed M u (IU823FO.degree a) t → Inner M t x → OD M u a.v x)
#check (@guessCountable : ∀ {M : Sets.{u}} [_z : ZF M] {a d : M.obj} {R : M.obj → M.obj → Prop},
  AD M → DefRel M R → Discerns M a R → M.Ordinal d → M.AtMost a d → M.AtMost a M.omega)
#check (@productWorld : ∀ {M N : Sets.{u}} [_z : ZF M] [_zn : ZF N] {c r : M.obj}
    {C R U X Y : N.obj} (J : Inclusion N M),
  ADPlus M → Cantor M c → Restricts J c r C R → EquivalenceOn N C R → OD N U U R →
    Twin N C R U X Y → LocalClosure J C → ProductWorld J c r C R U X Y)
#check (@fusionGap : ∀ {M : Sets.{u}} [_z : ZF M] {c r : M.obj},
  ADPlus M → Cantor M c → EquivalenceOn M c r → CodedFailure M c r → FusionGap M c r)
#check (@taggedOmission : ∀ {M : Sets.{u}} [_z : ZF M] {b c d f p s u : M.obj},
  ADPlus M → Cantor M c → PatternData M c p s d f b u → M.Ordinal d →
    CountableException M s b u → TaggedOmission M s b u)
#check (@forwardIff : ∀ {M : Sets.{u}} [_z : ZF M],
  AD M → ((∀ c q s, Cantor M c → IU611.Quotient M c q → SubHC M s →
    ¬ M.AtMost q s → Simultaneous M s) ↔ Formula.holds M.mem (F.qhcParams M) F.qhc))
#check (@pointwiseProgress : ∀ {M : Sets.{u}} [_z : ZF M] {c q s : M.obj},
  ADPlus M → Cantor M c → IU611.Quotient M c q → SubHC M s → ¬ M.AtMost q s →
    ¬ Simultaneous M s → Reflected M c q s)
#check (@languageProgress : ∀ {M : Sets.{u}} [_z : ZF M],
  Formula.holds M.mem (F.params M) F.positiveDeterminacy →
    ¬ Formula.holds M.mem (F.qhcParams M) F.qhc →
      ∃ C Q S, Cantor M C ∧ IU611.Quotient M C Q ∧ SubHC M S ∧
        ¬ M.AtMost Q S ∧ ¬ Simultaneous M S ∧ Reflected M C Q S)
#check @IU611.Martin.countableMeet
#check @IU611.Martin.noDescending
#check @IU611.Martin.representedQuotient
#check @IU611.Martin.chosenIndex
#check @IU611.Martin.caseITransfer
#check @IU611.Martin.codedAlternative
#check @IU611.Martin.languageResult
#check @IU611.L.languageObstructions
#check @IU611.L.Kernel.noReduction
#check @IU611.L.Kernel.pattern
#check @IU611.L.Kernel.patternData
#check @IU611.L.PatternData.assignment
#check @IU611.L.PatternData.atRoot
#check @IU611.L.injectionOD
#check @IU611.L.realCollapseOD
#check @IU611.L.rootTag
#check @IU611.L.replaceTag
#check @IU611.L.ordinalDecoding
#check @IU611.L.sharpHC
#check @IU611.Native.literal_simultaneous_of_ordinal_decoder
#check @IU611.qhc_verified
#check @IU611.qhc_two_to_three
#check @IU611.noInjectionPower
#check @IU611.F.adPlusH
#check @IU611.F.statementH
#check @IU611.Inclusion.noInjectionDown
#check @IU611.Inclusion.assignmentUp
#check @IU823FO.finite_execution
#check @IU823FO.program_bank
#print IU611.ZF
#print IU611.ADPlus
#print IU611.TC
#print IU611.HC
#print IU611.SubHC
#print IU611.Cantor
#print IU611.E0
#print IU611.Quotient
#print IU611.Simultaneous
#print IU611.IsW
#print IU611.QHC
#print IU611.L.Reduction
#print IU611.L.Natural
#print IU611.L.PatternData
#print IU611.Martin.CodedFailure
#print IU611.Hjorth.OD
#print IU611.Hjorth.Discerns
#print IU611.Hjorth.SmallUp
#print IU611.Hjorth.GenericChain
#print IU611.Hjorth.Coordinates
#print IU611.Hjorth.Resolves
#print IU611.Hjorth.Limits
#print IU611.Hjorth.ProductWorld
#print IU611.Hjorth.OnDegree
#print IU611.Hjorth.FusionGap
#print IU611.Hjorth.MinimalBad
#print IU611.Hjorth.Omission
#print IU611.Hjorth.TaggedOmission
#print IU611.Hjorth.PatternGap
#print IU611.Hjorth.Forward
#print IU611.Hjorth.Remainder
#print IU611.Hjorth.Reflected
#print axioms IU611.Hjorth.Numbers
#print axioms IU611.Hjorth.Program
#print axioms IU611.Hjorth.liftN
#print axioms IU611.Hjorth.liftInj
#print axioms IU611.Hjorth.liftSurj
#print axioms IU611.Hjorth.liftLt
#print axioms IU611.Hjorth.liftZero
#print axioms IU611.Hjorth.liftSucc
#print axioms IU611.Hjorth.edgeSource
#print axioms IU611.Hjorth.readUp
#print axioms IU611.Hjorth.valUp
#print axioms IU611.Hjorth.liftIter
#print axioms IU611.Hjorth.plusUp
#print axioms IU611.Hjorth.triUp
#print axioms IU611.Hjorth.cpUp
#print axioms IU611.Hjorth.pickUp
#print axioms IU611.Hjorth.loUp
#print axioms IU611.Hjorth.hiUp
#print axioms IU611.Hjorth.Follows
#print axioms IU611.Hjorth.liftTape
#print axioms IU611.Hjorth.bitUp
#print axioms IU611.Hjorth.Prim
#print axioms IU611.Hjorth.primUp
#print axioms IU611.Hjorth.Bridge
#print axioms IU611.Hjorth.direct
#print axioms IU611.Hjorth.Bridge.back
#print axioms IU611.Hjorth.Bridge.rightInv
#print axioms IU611.Hjorth.Bridge.leftInv
#print axioms IU611.Hjorth.Bridge.Rel
#print axioms IU611.Hjorth.Bridge.reverseRel
#print axioms IU611.Hjorth.Bridge.reverse
#print axioms IU611.Hjorth.Bridge.relate
#print axioms IU611.Hjorth.Bridge.Rel.unique
#print axioms IU611.Hjorth.Bridge.Rel.eqZero
#print axioms IU611.Hjorth.Bridge.simulate
#print axioms IU611.Hjorth.graphReflect
#print axioms IU611.Hjorth.reflectValue
#print axioms IU611.Hjorth.TableUp
#print axioms IU611.Hjorth.computesDown
#print axioms IU611.Hjorth.recoverReal
#print axioms IU611.Hjorth.lowerInside
#print axioms IU611.Hjorth.rowFn
#print axioms IU611.Hjorth.rowUp
#print axioms IU611.Hjorth.runInduction
#print axioms IU611.Hjorth.computesUp
#print axioms IU611.Hjorth.turingUp
#print axioms IU611.Hjorth.turingDown
#print axioms IU611.Hjorth.degreeUp
#print axioms IU611.Hjorth.innerJoin
#print axioms IU611.Hjorth.innerAdd
#print axioms IU611.Hjorth.tcPair
#print axioms IU611.Hjorth.tcOrdInside
#print axioms IU611.Hjorth.tcDegInside
#print axioms IU611.Hjorth.degOrd
#print axioms IU611.Hjorth.embedInner
#print axioms IU611.Hjorth.embedSeed
#print axioms IU611.Hjorth.tapeOrd
#print axioms IU611.Hjorth.degreeInside
#print axioms IU611.Hjorth.degreeHierarchy
#print axioms IU611.Hjorth.oracleAgreement
#print axioms IU611.Hjorth.sameDefinition
#print axioms IU611.Hjorth.restrictedInvariant
#print axioms IU611.Hjorth.pairBlind
#print axioms IU611.Hjorth.shiftBlind
#print axioms IU611.Hjorth.OD
#print axioms IU611.Hjorth.ordinalOD
#print axioms IU611.Hjorth.expressOD
#print axioms IU611.Hjorth.leftOD
#print axioms IU611.Hjorth.rightOD
#print axioms IU611.Hjorth.PureTwo
#print axioms IU611.Hjorth.PureThree
#print axioms IU611.Hjorth.odFrom
#print axioms IU611.Hjorth.odFromTwo
#print axioms IU611.Hjorth.orderedOD
#print axioms IU611.Hjorth.odFromThree
#print axioms IU611.Hjorth.constOD
#print axioms IU611.Hjorth.Updated
#print axioms IU611.Hjorth.updateOD
#print axioms IU611.Hjorth.finiteStack
#print axioms IU611.Hjorth.SliceRelation
#print axioms IU611.Hjorth.definedOD
#print axioms IU611.Hjorth.pureDefined
#print axioms IU611.Hjorth.pureGrow
#print axioms IU611.Hjorth.pureLevel
#print axioms IU611.Hjorth.pureInner
#print axioms IU611.Hjorth.levelOD
#print axioms IU611.Hjorth.innerOD
#print axioms IU611.Hjorth.pairOD
#print axioms IU611.Hjorth.seedOD
#print axioms IU611.Hjorth.localOD
#print axioms IU611.Hjorth.selectLeast
#print axioms IU611.Hjorth.odRank
#print axioms IU611.Hjorth.Guesses
#print axioms IU611.Hjorth.GuessPay
#print axioms IU611.Hjorth.guessDef
#print axioms IU611.Hjorth.bitsEq
#print axioms IU611.Hjorth.playUnique
#print axioms IU611.Hjorth.firstCannotWin
#print axioms IU611.Hjorth.Playable
#print axioms IU611.Hjorth.Good
#print axioms IU611.Hjorth.Replies
#print axioms IU611.Hjorth.repliesDef
#print axioms IU611.Hjorth.goodExists
#print axioms IU611.Hjorth.goodEq
#print axioms IU611.Hjorth.replyExists
#print axioms IU611.Hjorth.playableMove
#print axioms IU611.Hjorth.replyCausal
#print axioms IU611.Hjorth.replyCorrect
#print axioms IU611.Hjorth.blocked
#print axioms IU611.Hjorth.Stop
#print axioms IU611.Hjorth.wordD
#print axioms IU611.Hjorth.lengthD
#print axioms IU611.Hjorth.stopDef
#print axioms IU611.Hjorth.wordMatches
#print axioms IU611.Hjorth.stopExists
#print axioms IU611.Hjorth.moveAt
#print axioms IU611.Hjorth.Discerns
#print axioms IU611.Hjorth.stopUnique
#print axioms IU611.Hjorth.guessCountable
#print axioms IU611.Hjorth.odCountable
#print axioms IU611.Hjorth.smallFamily
#print axioms IU611.Hjorth.smallBits
#print axioms IU611.Hjorth.SmallUp
#print axioms IU611.Hjorth.SmallUp.sub
#print axioms IU611.Hjorth.SmallUp.square
#print axioms IU611.Hjorth.membersOD
#print axioms IU611.Hjorth.localCantor
#print axioms IU611.Hjorth.localPower
#print axioms IU611.Hjorth.LocalClosure
#print axioms IU611.Hjorth.localClosure
#print axioms IU611.Hjorth.dcSmall
#print axioms IU611.Hjorth.Timed
#print axioms IU611.Hjorth.timedStep
#print axioms IU611.Hjorth.dcTimed
#print axioms IU611.Hjorth.Dense
#print axioms IU611.Hjorth.Avoids
#print axioms IU611.Hjorth.Requirement
#print axioms IU611.Hjorth.meetRequirement
#print axioms IU611.Hjorth.GenericChain
#print axioms IU611.Hjorth.genericAvoiding
#print axioms IU611.Hjorth.genericChain
#print axioms IU611.Hjorth.chainBelow
#print axioms IU611.Hjorth.odD
#print axioms IU611.Hjorth.MinimalBad
#print axioms IU611.Hjorth.minimalBadSet
#print axioms IU611.Hjorth.Conditions
#print axioms IU611.Hjorth.conditionsExist
#print axioms IU611.Hjorth.Requirements
#print axioms IU611.Hjorth.requirementsExist
#print axioms IU611.Hjorth.conditionsSmall
#print axioms IU611.Hjorth.requirementsSmall
#print axioms IU611.Hjorth.another
#print axioms IU611.Hjorth.splitBad
#print axioms IU611.Hjorth.avoidBad
#print axioms IU611.Hjorth.denseCovers
#print axioms IU611.Hjorth.Omission
#print axioms IU611.Hjorth.omission
#print axioms IU611.Hjorth.TaggedOmission
#print axioms IU611.Hjorth.taggedOmission
#print axioms IU611.Hjorth.PatternGap
#print axioms IU611.Hjorth.patternGap
#print axioms IU611.Hjorth.cantorOD
#print axioms IU611.Hjorth.BadSet
#print axioms IU611.Hjorth.badSetExists
#print axioms IU611.Hjorth.Saturation
#print axioms IU611.Hjorth.saturate
#print axioms IU611.Hjorth.twinInCondition
#print axioms IU611.Hjorth.Link
#print axioms IU611.Hjorth.compatibleSplit
#print axioms IU611.Hjorth.conditionReal
#print axioms IU611.Hjorth.restrictBits
#print axioms IU611.Hjorth.cutAt
#print axioms IU611.Hjorth.diffBit
#print axioms IU611.Hjorth.conditionMeet
#print axioms IU611.Hjorth.distinctLink
#print axioms IU611.Hjorth.Grid
#print axioms IU611.Hjorth.gridExists
#print axioms IU611.Hjorth.productSub
#print axioms IU611.Hjorth.Locks
#print axioms IU611.Hjorth.Decides
#print axioms IU611.Hjorth.Apart
#print axioms IU611.Hjorth.gridCut
#print axioms IU611.Hjorth.denseDecides
#print axioms IU611.Hjorth.denseApart
#print axioms IU611.Hjorth.AllDense
#print axioms IU611.Hjorth.allDenseExists
#print axioms IU611.Hjorth.Live
#print axioms IU611.Hjorth.Fixed
#print axioms IU611.Hjorth.Resolves
#print axioms IU611.Hjorth.Limits
#print axioms IU611.Hjorth.locksUnique
#print axioms IU611.Hjorth.limitExists
#print axioms IU611.Hjorth.uniqueLimits
#print axioms IU611.Hjorth.denseUp
#print axioms IU611.Hjorth.lockUp
#print axioms IU611.Hjorth.meetLocal
#print axioms IU611.Hjorth.resolvesUp
#print axioms IU611.Hjorth.Both
#print axioms IU611.Hjorth.bothUp
#print axioms IU611.Hjorth.everyLocalStart
#print axioms IU611.Hjorth.pullLink
#print axioms IU611.Hjorth.reverseLink
#print axioms IU611.Hjorth.Hits
#print axioms IU611.Hjorth.denseBoth
#print axioms IU611.Hjorth.Coordinates
#print axioms IU611.Hjorth.coordinates
#print axioms IU611.Hjorth.ProductWorld
#print axioms IU611.Hjorth.productWorld
#print axioms IU611.Hjorth.OnDegree
#print axioms IU611.Hjorth.onDegree
#print axioms IU611.Hjorth.FusionGap
#print axioms IU611.Hjorth.fusionGap
#print axioms IU611.Hjorth.Forward
#print axioms IU611.Hjorth.forwardIff
#print axioms IU611.Hjorth.Remainder
#print axioms IU611.Hjorth.progress
#print axioms IU611.Hjorth.Reflected
#print axioms IU611.Hjorth.pointwiseProgress
#print axioms IU611.Hjorth.languageProgress
#print axioms IU611.Martin.countableMeet
#print axioms IU611.Martin.noDescending
#print axioms IU611.Martin.representedQuotient
#print axioms IU611.Martin.chosenIndex
#print axioms IU611.Martin.caseITransfer
#print axioms IU611.Martin.codedAlternative
#print axioms IU611.Martin.languageResult
#print axioms IU611.L.languageObstructions
#print axioms IU611.L.Kernel.noReduction
#print axioms IU611.L.Kernel.pattern
#print axioms IU611.L.Kernel.patternData
#print axioms IU611.L.PatternData.assignment
#print axioms IU611.L.PatternData.atRoot
#print axioms IU611.L.injectionOD
#print axioms IU611.L.realCollapseOD
#print axioms IU611.L.rootTag
#print axioms IU611.L.replaceTag
#print axioms IU611.L.ordinalDecoding
#print axioms IU611.L.sharpHC
#print axioms IU611.Native.literal_simultaneous_of_ordinal_decoder
#print axioms IU611.qhc_verified
#print axioms IU611.qhc_two_to_three
#print axioms IU611.noInjectionPower
#print axioms IU611.F.adPlusH
#print axioms IU611.F.statementH
#print axioms IU611.Inclusion.noInjectionDown
#print axioms IU611.Inclusion.assignmentUp
#print axioms IU823FO.finite_execution
#print axioms IU823FO.program_bank
