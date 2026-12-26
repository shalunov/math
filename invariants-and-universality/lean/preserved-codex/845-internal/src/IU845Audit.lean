import IU845Normalize
open IU845

#print IU845.L
#print IU845.E
#print IU845.ZF
#print IU845.Plays
#print IU845.Strategy
#print IU845.AD
#print IU845.Omega
#print IU845.Scope
#print IU845.QuotientMap
#print IU845.UF
#print IU845.Complete
#print IU845.UnitCut
#print IU845.CutSum
#print IU845.ContinuousAtEmpty
#print IU845.FiniteLaw
#print IU845.Probability
#print IU845.Fair
#print IU845.Borel
#print IU845.Completed
#print IU845.Represents
#print IU845.Represented
#print IU845.Indicator
#print IU845.Commutes
#print IU845.OpenSquare
#print IU845.Level
#print IU845.Test
#print IU845.Score
#print IU845.Integral01
#print IU845.ExpectedZero
#print IU845.RawZero
#print IU845.PositivePart
#print IU845.Receiver844
#print IU845.NullSwapGoal
#print IU845.RatioLawGoal
#print IU845.ZeroOne845

#check @IU845.internal_stages
#check @IU845.incomplete_non_baire
#check @IU845.representative_error_rows
#check @IU845.descend_exception
#check @IU845.normalized_preimages

#print axioms IU845.Sym
#print axioms IU845.L
#print axioms IU845.E
#print axioms IU845.Sub
#print axioms IU845.EmptySet
#print axioms IU845.Pair
#print axioms IU845.Power
#print axioms IU845.Succ
#print axioms IU845.InductiveSet
#print axioms IU845.Omega
#print axioms IU845.ZF
#print axioms IU845.OP
#print axioms IU845.At
#print axioms IU845.Graph
#print axioms IU845.MapOn
#print axioms IU845.InjectiveGraph
#print axioms IU845.Onto
#print axioms IU845.Equinum
#print axioms IU845.Product
#print axioms IU845.Plays
#print axioms IU845.Agree
#print axioms IU845.SameMove
#print axioms IU845.Strategy
#print axioms IU845.AD
#print axioms IU845.Intersection
#print axioms IU845.Diff
#print axioms IU845.Union
#print axioms IU845.Disjoint
#print axioms IU845.UF
#print axioms IU845.Meet
#print axioms IU845.Complete
#print axioms IU845.QuotientMap
#print axioms IU845.Frac
#print axioms IU845.Mul
#print axioms IU845.Add
#print axioms IU845.Smaller
#print axioms IU845.Below
#print axioms IU845.Less
#print axioms IU845.UnitCut
#print axioms IU845.FractionValue
#print axioms IU845.One
#print axioms IU845.SumFrac
#print axioms IU845.CutSum
#print axioms IU845.Decreasing
#print axioms IU845.Vanishes
#print axioms IU845.ContinuousAtEmpty
#print axioms IU845.FiniteLaw
#print axioms IU845.Probability
#print axioms IU845.MatchBits
#print axioms IU845.Cylinder
#print axioms IU845.Sigma
#print axioms IU845.Borel
#print axioms IU845.Fair
#print axioms IU845.Completed
#print axioms IU845.Null
#print axioms IU845.Pre
#print axioms IU845.Represents
#print axioms IU845.Indicator
#print axioms IU845.Represented
#print axioms IU845.Relation
#print axioms IU845.Row
#print axioms IU845.InRows
#print axioms IU845.Commutes
#print axioms IU845.OpenSquare
#print axioms IU845.Level
#print axioms IU845.Test
#print axioms IU845.Hits
#print axioms IU845.HitImage
#print axioms IU845.Score
#print axioms IU845.RawZero
#print axioms IU845.Integral01
#print axioms IU845.ExpectedZero
#print axioms IU845.PositivePart
#print axioms IU845.Scope
#print axioms IU845.Receiver844
#print axioms IU845.ZeroOne845
#print axioms IU845.D
#print axioms IU845.Atom
#print axioms IU845.atomParam
#print axioms IU845.atomVar
#print axioms IU845.letter
#print axioms IU845.dMem
#print axioms IU845.dEq
#print axioms IU845.dAnd
#print axioms IU845.dOr
#print axioms IU845.dNot
#print axioms IU845.dImp
#print axioms IU845.dIff
#print axioms IU845.dEx
#print axioms IU845.dAll
#print axioms IU845.atomLift
#print axioms IU845.dPair
#print axioms IU845.dOP
#print axioms IU845.dAt
#print axioms IU845.ZF.same
#print axioms IU845.ZF.emptyEq
#print axioms IU845.ZF.hasDiff
#print axioms IU845.ZF.hasInter
#print axioms IU845.ZF.hasOP
#print axioms IU845.ZF.uniqueOP
#print axioms IU845.opInj
#print axioms IU845.Graph.pair
#print axioms IU845.Graph.get
#print axioms IU845.Graph.uniq
#print axioms IU845.ZF.formGraph
#print axioms IU845.Bit
#print axioms IU845.ZF.bitGraph
#print axioms IU845.ZF.indicator
#print axioms IU845.Scope.distinct
#print axioms IU845.UF.notEmpty
#print axioms IU845.UF.up
#print axioms IU845.UF.meet
#print axioms IU845.UF.diff
#print axioms IU845.UF.notDisjoint
#print axioms IU845.UF.unionRight
#print axioms IU845.Indicator.value
#print axioms IU845.Indicator.atZero
#print axioms IU845.Indicator.atOne
#print axioms IU845.indicator_probability
#print axioms IU845.ZF.hitImage
#print axioms IU845.PositiveHit
#print axioms IU845.ZF.hitUnique
#print axioms IU845.scoreBit
#print axioms IU845.scoreGraph
#print axioms IU845.scopeEmptyValue
#print axioms IU845.integral_zero_iff
#print axioms IU845.zero_expected_iff_raw
#print axioms IU845.ZF.omegaInd
#print axioms IU845.ZF.succ_le
#print axioms IU845.ZF.zero_le
#print axioms IU845.ZF.compareNat
#print axioms IU845.Fails
#print axioms IU845.FirstFail
#print axioms IU845.ZF.firstFail
#print axioms IU845.incomplete_map
#print axioms IU845.ZF.pre
#print axioms IU845.Push
#print axioms IU845.ZF.push
#print axioms IU845.Push.ultra
#print axioms IU845.Free
#print axioms IU845.incomplete_has_free
#print axioms IU845.Free.tail
#print axioms IU845.Free.finite_change
#print axioms IU845.ZF.hasUnion
#print axioms IU845.ZF.relation
#print axioms IU845.ZF.row
#print axioms IU845.Err
#print axioms IU845.UF.errorRow
#print axioms IU845.representative_error_rows
#print axioms IU845.commutation_cover
#print axioms IU845.Borel.diff
#print axioms IU845.null_sub_borel
#print axioms IU845.descend_exception
#print axioms IU845.dominated_values
#print axioms IU845.Flip
#print axioms IU845.ZF.flip
#print axioms IU845.Flip.inSpace
#print axioms IU845.Flip.same
#print axioms IU845.Flip.reverses
#print axioms IU845.Refines
#print axioms IU845.Thin
#print axioms IU845.ThinSequence
#print axioms IU845.SmallCategory
#print axioms IU845.OpenTapes
#print axioms IU845.HasBP
#print axioms IU845.ZF.transOmega
#print axioms IU845.Flip.respects
#print axioms IU845.Flip.inv
#print axioms IU845.Saturate
#print axioms IU845.Thin.saturate
#print axioms IU845.ZF.saturateSequence
#print axioms IU845.free_bp_meager_open
#print axioms IU845.ZF.noCycle
#print axioms IU845.ZF.succInj
#print axioms IU845.ZF.natTrans
#print axioms IU845.ClosedRun
#print axioms IU845.ZF.run
#print axioms IU845.Before
#print axioms IU845.Fav
#print axioms IU845.Fav.anti
#print axioms IU845.ZF.firstBits
#print axioms IU845.Basic
#print axioms IU845.Basics
#print axioms IU845.ZF.cylinder
#print axioms IU845.ZF.basicSpace
#print axioms IU845.Avoid
#print axioms IU845.FirstCylinder
#print axioms IU845.FirstCylinder.properties
#print axioms IU845.FirstCylinder.unique
#print axioms IU845.Thin.first
#print axioms IU845.Down
#print axioms IU845.chainDown
#print axioms IU845.chainPoint
#print axioms IU845.refineDef
#print axioms IU845.cantor_baire
#print axioms IU845.free_not_bp
#print axioms IU845.incomplete_non_baire
#print axioms IU845.ZF.playSpace
#print axioms IU845.ZF.constPlay
#print axioms IU845.ZF.playEq
#print axioms IU845.Update
#print axioms IU845.ZF.update
#print axioms IU845.ZF.prev
#print axioms IU845.ZF.succEq
#print axioms IU845.ZF.succMem
#print axioms IU845.ZF.causal
#print axioms IU845.Strategy.agree
#print axioms IU845.Double
#print axioms IU845.Strategy.doubleEq
#print axioms IU845.Strategy.twice
#print axioms IU845.Strategy.firstLoop
#print axioms IU845.Larger
#print axioms IU845.largerUnique
#print axioms IU845.SecondStep
#print axioms IU845.Strategy.secondLoop
#print axioms IU845.Crosses
#print axioms IU845.CrossSet
#print axioms IU845.Wins
#print axioms IU845.ZF.crossSet
#print axioms IU845.ZF.crossGame
#print axioms IU845.firstImpossible
#print axioms IU845.crossOr
#print axioms IU845.secondImpossible
#print axioms IU845.no_free_ad
#print axioms IU845.complete_ad
#print axioms IU845.zero_one_law
#print axioms IU845.ZF.setSequence
#print axioms IU845.ZF.borelSome
#print axioms IU845.borelBase
#print axioms IU845.ZF.borelAll
#print axioms IU845.FiniteLaw.mono
#print axioms IU845.UnitCut.positive
#print axioms IU845.zero_of_small
#print axioms IU845.remove_null
#print axioms IU845.null_union_pair
#print axioms IU845.null_union
#print axioms IU845.Cylinder.borel
#print axioms IU845.Scope.zeroTape
#print axioms IU845.singletonZero
#print axioms IU845.smallCylinder
#print axioms IU845.testColumn
#print axioms IU845.counted_fibre_null
#print axioms IU845.commutes_raw
#print axioms IU845.internal_stages
#print axioms IU845.dEquinum
#print axioms IU845.dMul
#print axioms IU845.ProductBelow
#print axioms IU845.dProductBelow
#print axioms IU845.RatioMem
#print axioms IU845.dSmaller
#print axioms IU845.Ratio
#print axioms IU845.dRatioMem
#print axioms IU845.ZF.ratioGraph
#print axioms IU845.normalized_preimages
#print axioms IU845.RatioLawGoal
#print axioms IU845.NullSwapGoal

open Lean in
run_meta do
  let h := (← getEnv).header
  for m in h.moduleNames, d in h.moduleData do
    let names := d.imports.toList.map (fun i => toString i.module)
    IO.println ("IMPORT|" ++ toString m ++ "|" ++ String.intercalate "," names)
