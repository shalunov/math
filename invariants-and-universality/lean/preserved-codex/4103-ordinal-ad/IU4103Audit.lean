import IU4103Assembly
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.universes true
#print IU4103.target
#print IU4103.simultaneous
#print IU4103.PrefixGeometry
#print IU4103.covers
#print IU4103.countableWOReals
#print IU4103.countablyManyNoMaxTargets
#print IU4103.exceptional
#print IU4103.wellOrderable
#print IU4103.IsUpper
#print axioms IU4102.F
#print axioms IU4102.push
#print axioms IU4102.sat
#print axioms IU4102.el
#print axioms IU4102.sub
#print axioms IU4102.void
#print axioms IU4102.two
#print axioms IU4102.succ
#print axioms IU4102.induct
#print axioms IU4102.omega
#print axioms IU4102.ZF
#print axioms IU4102.pair
#print axioms IU4102.val
#print axioms IU4102.graph
#print axioms IU4102.emb
#print axioms IU4102.turns
#print axioms IU4102.obey
#print axioms IU4102.AD
#print axioms IU4102.le
#print axioms IU4102.tr
#print axioms IU4102.ord
#print axioms IU4102.lim
#print axioms IU4102.cls
#print axioms IU4102.fam
#print axioms IU4102.row
#print axioms IU4102.rel
#print axioms IU4102.ladder
#print axioms IU4102.code
#print axioms IU4102.hit
#print axioms IU4102.same
#print axioms IU4102.tower
#print axioms IU4102.rule
#print axioms IU4102.rules
#print axioms IU4102.eachRule
#print axioms IU4102.meet
#print axioms IU4102.legal
#print axioms IU4102.sup
#print axioms IU4102.tail
#print axioms IU4102.adm
#print axioms IU4102.cost
#print axioms IU4102.carries
#print axioms IU4102.bounds
#print axioms IU4102.statement
#check IU4103.ext
#print axioms IU4103.ext
#check IU4103.pairExists
#print axioms IU4103.pairExists
#check IU4103.pairEq
#print axioms IU4103.pairEq
#check IU4103.pairInj
#print axioms IU4103.pairInj
#check IU4103.typed
#print axioms IU4103.typed
#check IU4103.unique
#print axioms IU4103.unique
#check IU4103.total
#print axioms IU4103.total
#print axioms IU4103.Form.both
#print axioms IU4103.Form.alt
#print axioms IU4103.Form.iffF
#print axioms IU4103.Form.ex
#check IU4103.Form.andS
#print axioms IU4103.Form.andS
#check IU4103.Form.orS
#print axioms IU4103.Form.orS
#check IU4103.Form.iffS
#print axioms IU4103.Form.iffS
#check IU4103.Form.exS
#print axioms IU4103.Form.exS
#print axioms IU4103.Form.twoF
#print axioms IU4103.Form.pairF
#print axioms IU4103.Form.valF
#print axioms IU4103.Form.relF
#print axioms IU4103.Form.meetF
#check IU4103.Form.twoS
#print axioms IU4103.Form.twoS
#check IU4103.Form.pairS
#print axioms IU4103.Form.pairS
#check IU4103.Form.valS
#print axioms IU4103.Form.valS
#check IU4103.Form.relS
#print axioms IU4103.Form.relS
#check IU4103.Form.meetS
#print axioms IU4103.Form.meetS
#print axioms IU4103.internal
#check IU4103.sep
#print axioms IU4103.sep
#check IU4103.graphDomain
#print axioms IU4103.graphDomain
#check IU4103.makeGraph
#print axioms IU4103.makeGraph
#check IU4103.compose
#print axioms IU4103.compose
#print axioms IU4103.cell
#print axioms IU4103.cutRow
#print axioms IU4103.cellF
#print axioms IU4103.cutRowF
#check IU4103.cellS
#print axioms IU4103.cellS
#check IU4103.cutRowS
#print axioms IU4103.cutRowS
#check IU4103.cutRowExists
#print axioms IU4103.cutRowExists
#check IU4103.prefixFamily
#print axioms IU4103.prefixFamily
#check IU4103.supExists
#print axioms IU4103.supExists
#check IU4103.joint
#print axioms IU4103.joint
#print axioms IU4103.bad
#print axioms IU4103.badF
#check IU4103.badS
#print axioms IU4103.badS
#check IU4103.comparable
#print axioms IU4103.comparable
#check IU4103.upperPair
#print axioms IU4103.upperPair
#print axioms IU4103.boundedOn
#print axioms IU4103.small
#print axioms IU4103.observed
#print axioms IU4103.running
#print axioms IU4103.subF
#check IU4103.subS
#print axioms IU4103.subS
#print axioms IU4103.boundedOnF
#check IU4103.boundedOnS
#print axioms IU4103.boundedOnS
#print axioms IU4103.smallF
#check IU4103.smallS
#print axioms IU4103.smallS
#print axioms IU4103.observedF
#check IU4103.observedS
#print axioms IU4103.observedS
#print axioms IU4103.runningF
#check IU4103.runningS
#print axioms IU4103.runningS
#check IU4103.runningSequence
#print axioms IU4103.runningSequence
#check IU4103.runningMono
#print axioms IU4103.runningMono
#check IU4103.runningSucc
#print axioms IU4103.runningSucc
#check IU4103.runningSmall
#print axioms IU4103.runningSmall
#print axioms IU4103.trF
#check IU4103.trS
#print axioms IU4103.trS
#print axioms IU4103.ordF
#check IU4103.ordS
#print axioms IU4103.ordS
#print axioms IU4103.rowF
#check IU4103.rowS
#print axioms IU4103.rowS
#print axioms IU4103.ruleF
#check IU4103.ruleS
#print axioms IU4103.ruleS
#print axioms IU4103.supF
#check IU4103.supS
#print axioms IU4103.supS
#print axioms IU4103.segmentGraph
#print axioms IU4103.segmentGraphF
#check IU4103.segmentGraphS
#print axioms IU4103.segmentGraphS
#print axioms IU4103.tailF
#check IU4103.tailS
#print axioms IU4103.tailS
#print axioms IU4103.carrierGraph
#print axioms IU4103.carrierGraphF
#check IU4103.carrierGraphS
#print axioms IU4103.carrierGraphS
#print axioms IU4103.allows
#print axioms IU4103.allowsF
#check IU4103.allowsS
#print axioms IU4103.allowsS
#print axioms IU4103.vector
#print axioms IU4103.vectorF
#check IU4103.vectorS
#print axioms IU4103.vectorS
#print axioms IU4103.admF
#check IU4103.admS
#print axioms IU4103.admS
#print axioms IU4103.PrefixGeometry
#check IU4103.subOfLe
#print axioms IU4103.subOfLe
#check IU4103.subSup
#print axioms IU4103.subSup
#check IU4103.ordSup
#print axioms IU4103.ordSup
#check IU4103.reverseTail
#print axioms IU4103.reverseTail
#check IU4103.singletonEmb
#print axioms IU4103.singletonEmb
#check IU4103.intervalUpper
#print axioms IU4103.intervalUpper
#check IU4103.topEmbedding
#print axioms IU4103.topEmbedding
#check IU4103.ruleData
#print axioms IU4103.ruleData
#check IU4103.clsCongr
#print axioms IU4103.clsCongr
#print axioms IU4103.IsUpper
#check IU4103.fixedVectorUpperOfGeometry
#print axioms IU4103.fixedVectorUpperOfGeometry
#print axioms IU4103.obeysCaps
#print axioms IU4103.competing
#print axioms IU4103.exceptional
#print axioms IU4103.countablyManyNoMaxTargets
#print axioms IU4103.wellOrderable
#print axioms IU4103.obeysCapsF
#check IU4103.obeysCapsS
#print axioms IU4103.obeysCapsS
#print axioms IU4103.competingF
#check IU4103.competingS
#print axioms IU4103.competingS
#print axioms IU4103.exceptionalF
#check IU4103.exceptionalS
#print axioms IU4103.exceptionalS
#check IU4103.adjunction
#print axioms IU4103.adjunction
#check IU4103.pairBound
#print axioms IU4103.pairBound
#check IU4103.competingSet
#print axioms IU4103.competingSet
#check IU4103.capExtension
#print axioms IU4103.capExtension
#check IU4103.exceptionalSet
#print axioms IU4103.exceptionalSet
#check IU4103.finiteRunningUnions
#print axioms IU4103.finiteRunningUnions
#print axioms IU4103.indexHit
#print axioms IU4103.firstHit
#print axioms IU4103.subsetCode
#print axioms IU4103.indexHitF
#check IU4103.indexHitS
#print axioms IU4103.indexHitS
#print axioms IU4103.firstHitF
#check IU4103.firstHitS
#print axioms IU4103.firstHitS
#print axioms IU4103.subsetCodeF
#check IU4103.subsetCodeS
#print axioms IU4103.subsetCodeS
#check IU4103.targetRanks
#print axioms IU4103.targetRanks
#check IU4103.imageEmb
#print axioms IU4103.imageEmb
#check IU4103.targetCoding
#print axioms IU4103.targetCoding
#print axioms IU4103.countableWOReals
#check IU4103.secondAlternative
#print axioms IU4103.secondAlternative
#check IU4103.commonOrd
#print axioms IU4103.commonOrd
#check IU4103.compareOrd
#print axioms IU4103.compareOrd
#check IU4103.tailAntitone
#print axioms IU4103.tailAntitone
#print axioms IU4103.endpoint
#check IU4103.preceding
#print axioms IU4103.preceding
#print axioms IU4103.covers
#check IU4103.leastCost
#print axioms IU4103.leastCost
#check IU4103.asymm
#print axioms IU4103.asymm
#check IU4103.antisymm
#print axioms IU4103.antisymm
#check IU4103.ordMember
#print axioms IU4103.ordMember
#check IU4103.tailUnique
#print axioms IU4103.tailUnique
#check IU4103.restrictTail
#print axioms IU4103.restrictTail
#check IU4103.shorter
#print axioms IU4103.shorter
#check IU4103.tailStep
#print axioms IU4103.tailStep
#check IU4103.tailExists
#print axioms IU4103.tailExists
#print axioms IU4103.eligible
#print axioms IU4103.raise
#print axioms IU4103.eligibleF
#check IU4103.eligibleS
#print axioms IU4103.eligibleS
#print axioms IU4103.raiseF
#check IU4103.raiseS
#print axioms IU4103.raiseS
#check IU4103.successorVector
#print axioms IU4103.successorVector
#check IU4103.reachesSuccessor
#print axioms IU4103.reachesSuccessor
#print axioms IU4103.contributes
#print axioms IU4103.combined
#print axioms IU4103.contributesF
#check IU4103.contributesS
#print axioms IU4103.contributesS
#print axioms IU4103.combinedF
#check IU4103.combinedS
#print axioms IU4103.combinedS
#check IU4103.limitVector
#print axioms IU4103.limitVector
#check IU4103.transOfLe
#print axioms IU4103.transOfLe
#check IU4103.reachesLimit
#print axioms IU4103.reachesLimit
#check IU4103.successorCaps
#print axioms IU4103.successorCaps
#check IU4103.limitCaps
#print axioms IU4103.limitCaps
#check IU4103.extendOld
#print axioms IU4103.extendOld
#check IU4103.successorKeeps
#print axioms IU4103.successorKeeps
#check IU4103.limitKeeps
#print axioms IU4103.limitKeeps
#check IU4103.succOrd
#print axioms IU4103.succOrd
#check IU4103.omegaMembers
#print axioms IU4103.omegaMembers
#print axioms IU4103.highCut
#print axioms IU4103.best
#print axioms IU4103.highCutF
#check IU4103.highCutS
#print axioms IU4103.highCutS
#print axioms IU4103.bestF
#check IU4103.bestS
#print axioms IU4103.bestS
#check IU4103.highOrd
#print axioms IU4103.highOrd
#check IU4103.highUnique
#print axioms IU4103.highUnique
#check IU4103.finiteBest
#print axioms IU4103.finiteBest
#check IU4103.capStops
#print axioms IU4103.capStops
#check IU4103.smallTargetAttained
#print axioms IU4103.smallTargetAttained
#print axioms IU4103.capEntry
#print axioms IU4103.capList
#print axioms IU4103.indexed
#print axioms IU4103.capEntryF
#check IU4103.capEntryS
#print axioms IU4103.capEntryS
#print axioms IU4103.indexedF
#check IU4103.indexedS
#print axioms IU4103.indexedS
#print axioms IU4103.capListF
#check IU4103.capListS
#print axioms IU4103.capListS
#check IU4103.capUniverse
#print axioms IU4103.capUniverse
#check IU4103.emptyCaps
#print axioms IU4103.emptyCaps
#check IU4103.nextCaps
#print axioms IU4103.nextCaps
#print axioms IU4103.listed
#print axioms IU4103.peak
#print axioms IU4103.cofinalAt
#print axioms IU4103.listedF
#check IU4103.listedS
#print axioms IU4103.listedS
#print axioms IU4103.peakF
#check IU4103.peakS
#print axioms IU4103.peakS
#print axioms IU4103.succF
#check IU4103.succS
#print axioms IU4103.succS
#print axioms IU4103.cofinalAtF
#check IU4103.cofinalAtS
#print axioms IU4103.cofinalAtS
#check IU4103.listedBelow
#print axioms IU4103.listedBelow
#check IU4103.leTrans
#print axioms IU4103.leTrans
#check IU4103.peaks
#print axioms IU4103.peaks
#check IU4103.cofinalSequence
#print axioms IU4103.cofinalSequence
#print axioms IU4103.liftIndices
#print axioms IU4103.reindex
#check IU4103.reindexSat
#print axioms IU4103.reindexSat
#print axioms IU4103.stepAt
#print axioms IU4103.stepF
#check IU4103.stepS
#print axioms IU4103.stepS
#print axioms IU4103.grade
#print axioms IU4103.gradeF
#check IU4103.gradeS
#print axioms IU4103.gradeS
#print axioms IU4103.good
#print axioms IU4103.causal
#print axioms IU4103.goodF
#check IU4103.goodS
#print axioms IU4103.goodS
#check IU4103.agrees
#print axioms IU4103.agrees
#check IU4103.cutFailure
#print axioms IU4103.cutFailure
#check IU4103.pasting
#print axioms IU4103.pasting
#check IU4103.stageRecursion
#print axioms IU4103.stageRecursion
#print axioms IU4103.record
#print axioms IU4103.recordF
#check IU4103.recordS
#print axioms IU4103.recordS
#check IU4103.recordSet
#print axioms IU4103.recordSet
#print axioms IU4103.earlier
#check IU4103.capRecursion
#print axioms IU4103.capRecursion
#print axioms IU4103.simultaneous
#print axioms IU4103.target
#check IU4103.zeroStage
#print axioms IU4103.zeroStage
#check IU4103.upperFromCoverage
#print axioms IU4103.upperFromCoverage
