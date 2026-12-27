import IU611TruthUnique
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
open IU16410 IU611 IU611.L
universe u

#check (@IU611.L.sharpHC : ∀ {M : Sets.{u}} [_z : ZF M] (_ad : ADPlus M) {C : M.obj}, Cantor M C →
    ∃ T, ∃ ht : TC M (M.power C) T,
      let L := model ht.2.1
      let k := inc ht.2.1
      ZF L ∧ ADPlus L ∧ Formula.holds L.mem (F.params L) F.positiveDeterminacy ∧
      ∃ c, k.up c = C ∧ Shared k c ∧ k.up (L.power c) = M.power C ∧
        k.up L.omegaOne = M.omegaOne ∧
        (∃ θ, IsTheta L c θ ∧ IsTheta M C (k.up θ)) ∧
        (∃ b, AllHC L b ∧ AllHC M (k.up b) ∧ k.Full b ∧
          ∀ R, Square M R (k.up b) → ∃ r, Square L r b ∧ k.up r = R) ∧
        ∃ q, IU611.Quotient L c q ∧ IU611.Quotient M C (k.up q) ∧
          (∀ δ, L.Ordinal δ → ¬ L.AtMost q (L.power δ)) ∧
          ∀ S, SubHC M S → ¬ M.AtMost (k.up q) S →
            ∃ s, k.up s = S ∧ SubHC L s ∧ ¬ L.AtMost q s ∧
              (Simultaneous L s → Simultaneous M S) ∧
              (Simultaneous M S ∨ ∃ p r, L.Map p c s ∧ L.Onto p c s ∧
                Kernel L c p r ∧ EquivalenceOn L c r ∧ ¬ Reduction L c r))
#check (@IU611.L.modelZF : ∀ {M : Sets.{u}} [_z : ZF M] {a : M.obj}
  (ha : M.isTrans a), ZF (model ha))
#check (@IU611.L.localCode : ∀ {M : Sets.{u}} [_z : ZF M] {a c : M.obj},
  Cantor M c → InfinityBorel M a → BoundedCode M a c)
#check @IU611.L.Shared.positive
#check @IU611.L.Shared.family
#check @IU611.L.Shared.determined
#check @IU611.L.Shared.surjection
#check @IU611.L.printedSurjection
#check @IU611.L.Kernel.pattern
#check @IU611.L.model
#check @IU611.L.Derives.unique
#check @IU611.L.internalTruth
#check @IU611.L.levelZero
#check @IU611.L.Level.successor
#check @IU611.L.Level.limit
#check @IU611.L.Closed.reflect
#check @IU611.L.InL
#check @IU611.L.separateL
#check @IU611.L.replaceL
#check @IU611.L.canonical
#check @IU611.L.prune
#check @IU611.L.wordsReal
#check @IU611.L.foldExists
#check @IU611.L.foldDown
#check @IU611.L.presentationDown
#check @IU611.qhc_verified
#check @IU611.F.adPlusH
#check @IU611.F.statementH
#check @IU611.Inclusion.noInjectionDown
#check @IU611.Inclusion.assignmentUp

#print IU611.L.Inner
#print IU611.L.Level
#print IU611.L.Grow
#print IU611.L.Defined
#print IU611.L.Derives
#print IU611.L.Step
#print IU611.L.model
#print IU611.L.inc
#print IU611.L.Presentation
#print IU611.L.RealImage
#print IU611.L.Shared
#print IU611.L.CodeFor
#print IU611.L.BoundedCode
#print IU611.L.Kernel
#print IU611.L.Reduction
#print IU611.L.Separates

#print axioms IU611.L.Context
#print axioms IU611.L.Context.base
#print axioms IU611.L.Context.plus
#print axioms IU611.L.D
#print axioms IU611.L.root
#print axioms IU611.L.here
#print axioms IU611.L.there
#print axioms IU611.L.D.congr
#print axioms IU611.L.zipEnv
#print axioms IU611.L.D.combine
#print axioms IU611.L.D.and
#print axioms IU611.L.D.or
#print axioms IU611.L.D.iff
#print axioms IU611.L.D.imp
#print axioms IU611.L.D.not
#print axioms IU611.L.lower
#print axioms IU611.L.D.all
#print axioms IU611.L.D.ex
#print axioms IU611.L.D.unary
#print axioms IU611.L.D.binary
#print axioms IU611.L.A1
#print axioms IU611.L.A2
#print axioms IU611.L.one
#print axioms IU611.L.two
#print axioms IU611.L.D.eq
#print axioms IU611.L.D.mem
#print axioms IU611.L.D.sub
#print axioms IU611.L.D.trans
#print axioms IU611.L.D.ord
#print axioms IU611.L.D.pair
#print axioms IU611.L.D.op
#print axioms IU611.L.D.edge
#print axioms IU611.L.D.map
#print axioms IU611.L.D.graph
#print axioms IU611.L.D.get
#print axioms IU611.L.D.succ
#print axioms IU611.L.D.power
#print axioms IU611.L.D.union
#print axioms IU611.L.prev
#print axioms IU611.L.separate
#print axioms IU611.L.replace
#print axioms IU611.L.buildGraph
#print axioms IU611.L.leastOrd
#print axioms IU611.L.graphExt
#print axioms IU611.L.restrictFn
#print axioms IU611.L.restricted
#print axioms IU611.L.Rule
#print axioms IU611.L.Rule.Run
#print axioms IU611.L.Rule.Value
#print axioms IU611.L.Rule.runD
#print axioms IU611.L.Rule.valueD
#print axioms IU611.L.Rule.runRestrict
#print axioms IU611.L.Rule.compatible
#print axioms IU611.L.Rule.unique
#print axioms IU611.L.Rule.past
#print axioms IU611.L.Rule.assemble
#print axioms IU611.L.Rule.existsRun
#print axioms IU611.L.Rule.total
#print axioms IU611.L.Stacks
#print axioms IU611.L.Pushes
#print axioms IU611.L.D.stacks
#print axioms IU611.L.D.pushes
#print axioms IU611.L.num
#print axioms IU611.L.numMem
#print axioms IU611.L.constStack
#print axioms IU611.L.prepend
#print axioms IU611.L.stackView
#print axioms IU611.L.pushView
#print axioms IU611.L.approximate
#print axioms IU611.L.Node
#print axioms IU611.L.Atom
#print axioms IU611.L.Impl
#print axioms IU611.L.ForallN
#print axioms IU611.L.Step
#print axioms IU611.L.ClosedIn
#print axioms IU611.L.Derives
#print axioms IU611.L.D.node
#print axioms IU611.L.D.atom
#print axioms IU611.L.D.impl
#print axioms IU611.L.D.forallN
#print axioms IU611.L.D.step
#print axioms IU611.L.D.derives
#print axioms IU611.L.join
#print axioms IU611.L.adjoin
#print axioms IU611.L.joinH
#print axioms IU611.L.adjoinH
#print axioms IU611.L.stepMono
#print axioms IU611.L.subproof
#print axioms IU611.L.derivesAtom
#print axioms IU611.L.derivesImpl
#print axioms IU611.L.derivesAll
#print axioms IU611.L.Holds
#print axioms IU611.L.width
#print axioms IU611.L.finiteSupport
#print axioms IU611.L.node
#print axioms IU611.L.code
#print axioms IU611.L.isNode
#print axioms IU611.L.satisfies
#print axioms IU611.L.Slice
#print axioms IU611.L.Defined
#print axioms IU611.L.DefStage
#print axioms IU611.L.D.defined
#print axioms IU611.L.D.defStage
#print axioms IU611.L.defExists
#print axioms IU611.L.definedBy
#print axioms IU611.L.conjH
#print axioms IU611.L.disjH
#print axioms IU611.L.exH
#print axioms IU611.L.subH
#print axioms IU611.L.transH
#print axioms IU611.L.ordH
#print axioms IU611.L.definedSub
#print axioms IU611.L.selfDefined
#print axioms IU611.L.oldDefined
#print axioms IU611.L.ordDefined
#print axioms IU611.L.defUnique
#print axioms IU611.L.powerTrans
#print axioms IU611.L.tcInside
#print axioms IU611.L.cantorTC
#print axioms IU611.L.Grow
#print axioms IU611.L.D.grow
#print axioms IU611.L.growExists
#print axioms IU611.L.hierarchy
#print axioms IU611.L.Level
#print axioms IU611.L.Inner
#print axioms IU611.L.D.level
#print axioms IU611.L.D.inner
#print axioms IU611.L.levelExists
#print axioms IU611.L.Level.unique
#print axioms IU611.L.Level.mem
#print axioms IU611.L.Level.mono
#print axioms IU611.L.Level.lt
#print axioms IU611.L.Level.trans
#print axioms IU611.L.levelZero
#print axioms IU611.L.Level.successor
#print axioms IU611.L.Level.limit
#print axioms IU611.L.Level.height
#print axioms IU611.L.Level.inner
#print axioms IU611.L.innerOrdinal
#print axioms IU611.L.Inner.down
#print axioms IU611.L.compareSub
#print axioms IU611.L.unionOrd
#print axioms IU611.L.leastUnique
#print axioms IU611.L.collect
#print axioms IU611.L.boundSet
#print axioms IU611.L.D.holds
#print axioms IU611.L.InL
#print axioms IU611.L.D.eval
#print axioms IU611.L.Probe
#print axioms IU611.L.D.probe
#print axioms IU611.L.probeMonoAux
#print axioms IU611.L.probeMono
#print axioms IU611.L.probeExists
#print axioms IU611.L.probeApply
#print axioms IU611.L.Bounds
#print axioms IU611.L.D.trueH
#print axioms IU611.L.D.bounds
#print axioms IU611.L.boundsMono
#print axioms IU611.L.boundsExists
#print axioms IU611.L.Roof
#print axioms IU611.L.D.roof
#print axioms IU611.L.roofExists
#print axioms IU611.L.Beyond
#print axioms IU611.L.Next
#print axioms IU611.L.D.beyond
#print axioms IU611.L.D.nextD
#print axioms IU611.L.nextExists
#print axioms IU611.L.climb
#print axioms IU611.L.Closed
#print axioms IU611.L.stepRun
#print axioms IU611.L.closedExists
#print axioms IU611.L.Closed.lim
#print axioms IU611.L.Closed.finite
#print axioms IU611.L.Closed.reflect
#print axioms IU611.L.finiteParameters
#print axioms IU611.L.comprehension
#print axioms IU611.L.renH
#print axioms IU611.L.separateL
#print axioms IU611.L.replaceL
#print axioms IU611.L.pairL
#print axioms IU611.L.unionL
#print axioms IU611.L.powerL
#print axioms IU611.L.Short
#print axioms IU611.L.D.short
#print axioms IU611.L.pickDomain
#print axioms IU611.L.domainH
#print axioms IU611.L.Short.sub
#print axioms IU611.L.firstL
#print axioms IU611.L.Obj
#print axioms IU611.L.edgeDown
#print axioms IU611.L.getL
#print axioms IU611.L.model
#print axioms IU611.L.inc
#print axioms IU611.L.upHolds
#print axioms IU611.L.upPush
#print axioms IU611.L.innerMap
#print axioms IU611.L.innerShort
#print axioms IU611.L.innerOrdinalIff
#print axioms IU611.L.upOne
#print axioms IU611.L.upTwo
#print axioms IU611.L.modelZF
#print axioms IU611.L.WF
#print axioms IU611.L.Fold
#print axioms IU611.L.Partial
#print axioms IU611.L.D.wf
#print axioms IU611.L.D.fold
#print axioms IU611.L.D.partialD
#print axioms IU611.L.Fold.step
#print axioms IU611.L.foldCompatible
#print axioms IU611.L.foldUnique
#print axioms IU611.L.foldMax
#print axioms IU611.L.foldExists
#print axioms IU611.L.rangeExists
#print axioms IU611.L.Fold.wf
#print axioms IU611.L.Fold.trans
#print axioms IU611.L.Presentation
#print axioms IU611.L.inverseOn
#print axioms IU611.L.present
#print axioms IU611.L.Presentation.hc
#print axioms IU611.L.D.square
#print axioms IU611.L.D.pres
#print axioms IU611.L.Product
#print axioms IU611.L.Small
#print axioms IU611.L.productExists
#print axioms IU611.L.powersMono
#print axioms IU611.L.omegaSmall
#print axioms IU611.L.smallProduct
#print axioms IU611.L.powerToCantor
#print axioms IU611.L.Reads
#print axioms IU611.L.D.reads
#print axioms IU611.L.readsUnique
#print axioms IU611.L.readsHC
#print axioms IU611.L.codeDomain
#print axioms IU611.L.RealImage
#print axioms IU611.L.AllHC
#print axioms IU611.L.allHCExists
#print axioms IU611.L.RealImage.sub
#print axioms IU611.L.subHCRealImage
#print axioms IU611.L.RealImage.total
#print axioms IU611.L.printedSurjection
#print axioms IU611.L.wfDown
#print axioms IU611.L.foldUp
#print axioms IU611.L.foldDown
#print axioms IU611.L.productUp
#print axioms IU611.L.squareDown
#print axioms IU611.L.presentationDown
#print axioms IU611.L.hcDown
#print axioms IU611.L.hcUp
#print axioms IU611.L.allHCUp
#print axioms IU611.L.imageFull
#print axioms IU611.L.subHCDown
#print axioms IU611.L.streamsSmall
#print axioms IU611.L.twoSub
#print axioms IU611.L.cantorBaire
#print axioms IU611.L.cantorSmall
#print axioms IU611.L.realSelf
#print axioms IU611.L.Small.real
#print axioms IU611.L.RealImage.product
#print axioms IU611.L.Shared
#print axioms IU611.L.canonical
#print axioms IU611.L.Shared.naturals
#print axioms IU611.L.Shared.relation
#print axioms IU611.L.Shared.function
#print axioms IU611.L.Shared.stream
#print axioms IU611.L.Shared.space
#print axioms IU611.L.Shared.family
#print axioms IU611.L.Shared.quotient
#print axioms IU611.L.ontoDown
#print axioms IU611.L.ontoUp
#print axioms IU611.L.Shared.surjection
#print axioms IU611.L.Shared.theta
#print axioms IU611.L.belowImage
#print axioms IU611.L.squareUp
#print axioms IU611.L.causalDown
#print axioms IU611.L.Shared.ad
#print axioms IU611.L.Shared.dc
#print axioms IU611.L.sequencesSmall
#print axioms IU611.L.liftSequence
#print axioms IU611.L.Words
#print axioms IU611.L.wordsExist
#print axioms IU611.L.pad
#print axioms IU611.L.wordsReal
#print axioms IU611.L.oneUp
#print axioms IU611.L.twoUp
#print axioms IU611.L.natSuccSub
#print axioms IU611.L.Shared.turn
#print axioms IU611.L.Shared.history
#print axioms IU611.L.Shared.words
#print axioms IU611.L.Shared.positions
#print axioms IU611.L.Shared.follows
#print axioms IU611.L.Shared.wins
#print axioms IU611.L.Shared.determined
#print axioms IU611.L.Shared.plays
#print axioms IU611.L.through
#print axioms IU611.L.Shared.continuous
#print axioms IU611.L.Shared.ordinal
#print axioms IU611.L.CodeFor
#print axioms IU611.L.BoundedCode
#print axioms IU611.L.D.child
#print axioms IU611.L.D.treeEval
#print axioms IU611.L.mapDom
#print axioms IU611.L.subDom
#print axioms IU611.L.mapSub
#print axioms IU611.L.restrictMap
#print axioms IU611.L.mapEmpty
#print axioms IU611.L.childLength
#print axioms IU611.L.childEq
#print axioms IU611.L.wordIff
#print axioms IU611.L.childIff
#print axioms IU611.L.treeDown
#print axioms IU611.L.evaluationDown
#print axioms IU611.L.Shared.realImageDown
#print axioms IU611.L.Shared.borel
#print axioms IU611.L.truthIndex
#print axioms IU611.L.Witness
#print axioms IU611.L.Pick
#print axioms IU611.L.D.witness
#print axioms IU611.L.D.pick
#print axioms IU611.L.pickExists
#print axioms IU611.L.pickUnique
#print axioms IU611.L.Trace
#print axioms IU611.L.D.trace
#print axioms IU611.L.Trace.sub
#print axioms IU611.L.Trace.empty
#print axioms IU611.L.subExtMap
#print axioms IU611.L.prefixIn
#print axioms IU611.L.succBelow
#print axioms IU611.L.Trace.unique
#print axioms IU611.L.updateStream
#print axioms IU611.L.Retained
#print axioms IU611.L.retainedExists
#print axioms IU611.L.traceExtend
#print axioms IU611.L.partialRange
#print axioms IU611.L.Retained.real
#print axioms IU611.L.Retained.next
#print axioms IU611.L.intersect
#print axioms IU611.L.cantorPoint
#print axioms IU611.L.prune
#print axioms IU611.L.Alphabet
#print axioms IU611.L.support
#print axioms IU611.L.rankSubset
#print axioms IU611.L.RealImage.forward
#print axioms IU611.L.Renaming
#print axioms IU611.L.renameExists
#print axioms IU611.L.Renaming.send
#print axioms IU611.L.Renaming.label
#print axioms IU611.L.Renaming.root
#print axioms IU611.L.Renaming.tree
#print axioms IU611.L.Renaming.eval
#print axioms IU611.L.Renaming.code
#print axioms IU611.L.localCode
#print axioms IU611.L.Shared.positive
#print axioms IU611.L.Kernel
#print axioms IU611.L.EquivalenceOn
#print axioms IU611.L.Reduction
#print axioms IU611.L.Separates
#print axioms IU611.L.kernelExists
#print axioms IU611.L.Kernel.equiv
#print axioms IU611.L.Kernel.noReduction
#print axioms IU611.L.Kernel.pattern
#print axioms IU611.L.Shared.power
#print axioms IU611.L.Shared.first
#print axioms IU611.L.Shared.sharpHC
#print axioms IU611.L.Shared.problem
#print axioms IU611.L.sharpHC
#print axioms IU611.L.filterTable
#print axioms IU611.L.derivesStep
#print axioms IU611.L.Derives.invert
#print axioms IU611.L.Derives.induction
#print axioms IU611.L.Node.inj
#print axioms IU611.L.Node.ne
#print axioms IU611.L.Atom.tags
#print axioms IU611.L.Atom.unique
#print axioms IU611.L.notOneTwo
#print axioms IU611.L.notThreeTwo
#print axioms IU611.L.notThreeOne
#print axioms IU611.L.Atom.notImpl
#print axioms IU611.L.Atom.notAll
#print axioms IU611.L.Derives.unique
#print axioms IU611.L.internalTruth
