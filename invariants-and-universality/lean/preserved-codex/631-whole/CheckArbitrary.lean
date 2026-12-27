import IU631AProducts
open IU16410 IU823FO IU633FO
open InvariantsUniversality.Chapter6.InternalJ
open IU631Arbitrary
universe u

example : ∀ (M : IU823FO.Model.{u}), IU823FO.AD M → ∀ (K P : M.obj),
    (IU633FO.model M).ordinal K →
    (∀ a, M.mem a K → ¬ (IU633FO.model M).full K a) →
    ∀ n : IU823FO.N M, S (S 1) ≤ n →
    ((K = M.omega ∧ P = M.pair K K) ∨
      (M.mem M.omega K ∧ ¬ (IU633FO.model M).omegaCofinal M.omega K ∧ P = M.pair K K) ∨
      (M.mem M.omega K ∧ (IU633FO.model M).omegaCofinal M.omega K ∧
        (IU633FO.model M).partition M.omega K P ∧ n = S (S 1))) →
    ((∃ W, Witness M n (cart M (quot M) K) W) ↔ ∃ f, Test n K P f) ∧
    ((∃ f, Test n K P f) → Unordered n (cart M (quot M) K)) :=
  IU631Arbitrary.printed_products_6_3_1

set_option pp.universes true
set_option pp.proofs false
#print IU823FO.Model
#print IU823FO.N
#print IU823FO.AD
#print IU823FO.Wins
#print IU633.M.ordinal
#print IU633.M.full
#print IU633.M.omegaCofinal
#print IU633.M.partition
#print IU633FO.model
#print IU633FO.cart
#print InvariantsUniversality.Chapter6.InternalJ.cantor
#print InvariantsUniversality.Chapter6.InternalJ.quot
#print InvariantsUniversality.Chapter6.InternalJ.cls
#print InvariantsUniversality.Chapter6.InternalJ.tailEq
#print InvariantsUniversality.Chapter6.InternalJ.graph
#print InvariantsUniversality.Chapter6.InternalJ.full
#print InvariantsUniversality.Chapter6.InternalJ.app
#print InvariantsUniversality.Chapter6.InternalJ.triple
#print InvariantsUniversality.Chapter6.InternalJ.Witness
#print InvariantsUniversality.Chapter6.InternalJ.InjTuple
#print InvariantsUniversality.Chapter6.InternalJ.Equinumerous
#print IU631Arbitrary.three
#print IU631Arbitrary.ProdQ
#print IU631Arbitrary.Size
#print IU631Arbitrary.Unordered
#print IU631Arbitrary.H
#print IU631Arbitrary.Test
#print IU631Arbitrary.printed_products_6_3_1
#check @IU631FO.native_mixed_subset
#print axioms IU631FO.native_mixed_subset
#check @IU631FO.PairTest.index_constancy
#print axioms IU631FO.PairTest.index_constancy
#check @IU631FO.singleToCharts
#print axioms IU631FO.singleToCharts
#check @IU633FO.printed_rectangles_6_3_3
#print axioms IU633FO.printed_rectangles_6_3_3
#check @InvariantsUniversality.Chapter6.InternalJ.fixedJ
#print axioms InvariantsUniversality.Chapter6.InternalJ.fixedJ
#check @InvariantsUniversality.Chapter6.InternalJ.row_swap
#print axioms InvariantsUniversality.Chapter6.InternalJ.row_swap
#check @InvariantsUniversality.Chapter6.InternalJ.supportGraphBijection
#print axioms InvariantsUniversality.Chapter6.InternalJ.supportGraphBijection
#check @InvariantsUniversality.Chapter6.InternalJ.supportGraphTagged
#print axioms InvariantsUniversality.Chapter6.InternalJ.supportGraphTagged
#check @InvariantsUniversality.Chapter6.InternalJ.fixedJForRectangles
#print axioms InvariantsUniversality.Chapter6.InternalJ.fixedJForRectangles
#check @InvariantsUniversality.Chapter6.InternalJ.printed_open_window_three
#print axioms InvariantsUniversality.Chapter6.InternalJ.printed_open_window_three
#check @InvariantsUniversality.Chapter6.InternalJ.printed_single_window_three
#print axioms InvariantsUniversality.Chapter6.InternalJ.printed_single_window_three
#check @InvariantsUniversality.Chapter6.InternalJ.omega_product_equinumerous
#print axioms InvariantsUniversality.Chapter6.InternalJ.omega_product_equinumerous
#check @InvariantsUniversality.Chapter6.InternalJ.omegaProductAllOrdered
#print axioms InvariantsUniversality.Chapter6.InternalJ.omegaProductAllOrdered
#check @InvariantsUniversality.Chapter6.InternalJ.omegaProductUnorderedTernary
#print axioms InvariantsUniversality.Chapter6.InternalJ.omegaProductUnorderedTernary
#check @IU631Arbitrary.three
#print axioms IU631Arbitrary.three
#check @IU631Arbitrary.ProdQ
#print axioms IU631Arbitrary.ProdQ
#check @IU631Arbitrary.Size
#print axioms IU631Arbitrary.Size
#check @IU631Arbitrary.Unordered
#print axioms IU631Arbitrary.Unordered
#check @IU631Arbitrary.atG
#print axioms IU631Arbitrary.atG
#check @IU631Arbitrary.canonG
#print axioms IU631Arbitrary.canonG
#check @IU631Arbitrary.bijInj
#print axioms IU631Arbitrary.bijInj
#check @IU631Arbitrary.from33
#print axioms IU631Arbitrary.from33
#check @IU631Arbitrary.to33
#print axioms IU631Arbitrary.to33
#check @IU631Arbitrary.sizeSet
#print axioms IU631Arbitrary.sizeSet
#check @IU631Arbitrary.fromSize
#print axioms IU631Arbitrary.fromSize
#check @IU631Arbitrary.ran
#print axioms IU631Arbitrary.ran
#check @IU631Arbitrary.ranE
#print axioms IU631Arbitrary.ranE
#check @IU631Arbitrary.ranV
#print axioms IU631Arbitrary.ranV
#check @IU631Arbitrary.ranSize
#print axioms IU631Arbitrary.ranSize
#check @IU631Arbitrary.ordered
#print axioms IU631Arbitrary.ordered
#check @IU631Arbitrary.zero
#print axioms IU631Arbitrary.zero
#check @IU631Arbitrary.one
#print axioms IU631Arbitrary.one
#check @IU631Arbitrary.two
#print axioms IU631Arbitrary.two
#check @IU631Arbitrary.first
#print axioms IU631Arbitrary.first
#check @IU631Arbitrary.threeCases
#print axioms IU631Arbitrary.threeCases
#check @IU631Arbitrary.distinct
#print axioms IU631Arbitrary.distinct
#check @IU631Arbitrary.tupleThree
#print axioms IU631Arbitrary.tupleThree
#check @IU631Arbitrary.put3
#print axioms IU631Arbitrary.put3
#check @IU631Arbitrary.putV
#print axioms IU631Arbitrary.putV
#check @IU631Arbitrary.p0
#print axioms IU631Arbitrary.p0
#check @IU631Arbitrary.p1
#print axioms IU631Arbitrary.p1
#check @IU631Arbitrary.p2
#print axioms IU631Arbitrary.p2
#check @IU631Arbitrary.threeSize
#print axioms IU631Arbitrary.threeSize
#check @IU631Arbitrary.sizeThree
#print axioms IU631Arbitrary.sizeThree
#check @IU631Arbitrary.ternaryU
#print axioms IU631Arbitrary.ternaryU
#check @IU631Arbitrary.Window
#print axioms IU631Arbitrary.Window
#check @IU631Arbitrary.Args
#print axioms IU631Arbitrary.Args
#check @IU631Arbitrary.Rule
#print axioms IU631Arbitrary.Rule
#check @IU631Arbitrary.rule3
#print axioms IU631Arbitrary.rule3
#check @IU631Arbitrary.argsSet
#print axioms IU631Arbitrary.argsSet
#check @IU631Arbitrary.enumAt
#print axioms IU631Arbitrary.enumAt
#check @IU631Arbitrary.leastTable
#print axioms IU631Arbitrary.leastTable
#check @IU631Arbitrary.leastV
#print axioms IU631Arbitrary.leastV
#check @IU631Arbitrary.leastE
#print axioms IU631Arbitrary.leastE
#check @IU631Arbitrary.left
#print axioms IU631Arbitrary.left
#check @IU631Arbitrary.leftE
#print axioms IU631Arbitrary.leftE
#check @IU631Arbitrary.leftV
#print axioms IU631Arbitrary.leftV
#check @IU631Arbitrary.fallback
#print axioms IU631Arbitrary.fallback
#check @IU631Arbitrary.assemble
#print axioms IU631Arbitrary.assemble
#check @IU631Arbitrary.fresh
#print axioms IU631Arbitrary.fresh
#check @IU631Arbitrary.addOne
#print axioms IU631Arbitrary.addOne
#check @IU631Arbitrary.pad
#print axioms IU631Arbitrary.pad
#check @IU631Arbitrary.insideNat
#print axioms IU631Arbitrary.insideNat
#check @IU631Arbitrary.enough
#print axioms IU631Arbitrary.enough
#check @IU631Arbitrary.pos
#print axioms IU631Arbitrary.pos
#check @IU631Arbitrary.posV
#print axioms IU631Arbitrary.posV
#check @IU631Arbitrary.posCode
#print axioms IU631Arbitrary.posCode
#check @IU631Arbitrary.table
#print axioms IU631Arbitrary.table
#check @IU631Arbitrary.tableV
#print axioms IU631Arbitrary.tableV
#check @IU631Arbitrary.tableE
#print axioms IU631Arbitrary.tableE
#check @IU631Arbitrary.encode
#print axioms IU631Arbitrary.encode
#check @IU631Arbitrary.record
#print axioms IU631Arbitrary.record
#check @IU631Arbitrary.recordV
#print axioms IU631Arbitrary.recordV
#check @IU631Arbitrary.readBack
#print axioms IU631Arbitrary.readBack
#check @IU631Arbitrary.fullCart
#print axioms IU631Arbitrary.fullCart
#check @IU631Arbitrary.padTags
#print axioms IU631Arbitrary.padTags
#check @IU631Arbitrary.qPoint
#print axioms IU631Arbitrary.qPoint
#check @IU631Arbitrary.singleNec
#print axioms IU631Arbitrary.singleNec
#check @IU631Arbitrary.blockGraph
#print axioms IU631Arbitrary.blockGraph
#check @IU631Arbitrary.good
#print axioms IU631Arbitrary.good
#check @IU631Arbitrary.earlier
#print axioms IU631Arbitrary.earlier
#check @IU631Arbitrary.key
#print axioms IU631Arbitrary.key
#check @IU631Arbitrary.keyV
#print axioms IU631Arbitrary.keyV
#check @IU631Arbitrary.lost
#print axioms IU631Arbitrary.lost
#check @IU631Arbitrary.keep
#print axioms IU631Arbitrary.keep
#check @IU631Arbitrary.ordinal
#print axioms IU631Arbitrary.ordinal
#check @IU631Arbitrary.sameClass
#print axioms IU631Arbitrary.sameClass
#check @IU631Arbitrary.allPairs
#print axioms IU631Arbitrary.allPairs
#check @IU631Arbitrary.bijFull
#print axioms IU631Arbitrary.bijFull
#check @IU631Arbitrary.tri
#print axioms IU631Arbitrary.tri
#check @IU631Arbitrary.mixedCover
#print axioms IU631Arbitrary.mixedCover
#check @IU631Arbitrary.lowNec
#print axioms IU631Arbitrary.lowNec
#check @IU631Arbitrary.makeU
#print axioms IU631Arbitrary.makeU
#check @IU631Arbitrary.carry
#print axioms IU631Arbitrary.carry
#check @IU631Arbitrary.shiftGraph
#print axioms IU631Arbitrary.shiftGraph
#check @IU631Arbitrary.lowPos
#print axioms IU631Arbitrary.lowPos
#check @IU631Arbitrary.omegaEq
#print axioms IU631Arbitrary.omegaEq
#check @IU631Arbitrary.threeV
#print axioms IU631Arbitrary.threeV
#check @IU631Arbitrary.coord
#print axioms IU631Arbitrary.coord
#check @IU631Arbitrary.coordV
#print axioms IU631Arbitrary.coordV
#check @IU631Arbitrary.extract
#print axioms IU631Arbitrary.extract
#check @IU631Arbitrary.tagsV
#print axioms IU631Arbitrary.tagsV
#check @IU631Arbitrary.extractV
#print axioms IU631Arbitrary.extractV
#check @IU631Arbitrary.sections
#print axioms IU631Arbitrary.sections
#check @IU631Arbitrary.fillAll
#print axioms IU631Arbitrary.fillAll
#check @IU631Arbitrary.win
#print axioms IU631Arbitrary.win
#check @IU631Arbitrary.winV
#print axioms IU631Arbitrary.winV
#check @IU631Arbitrary.highPos
#print axioms IU631Arbitrary.highPos
#check @IU631Arbitrary.score
#print axioms IU631Arbitrary.score
#check @IU631Arbitrary.scoreV
#print axioms IU631Arbitrary.scoreV
#check @IU631Arbitrary.scoreAt
#print axioms IU631Arbitrary.scoreAt
#check @IU631Arbitrary.Pool
#print axioms IU631Arbitrary.Pool
#check @IU631Arbitrary.collect
#print axioms IU631Arbitrary.collect
#check @IU631Arbitrary.Covers
#print axioms IU631Arbitrary.Covers
#check @IU631Arbitrary.cap
#print axioms IU631Arbitrary.cap
#check @IU631Arbitrary.capV
#print axioms IU631Arbitrary.capV
#check @IU631Arbitrary.coverCap
#print axioms IU631Arbitrary.coverCap
#check @IU631Arbitrary.ltCap
#print axioms IU631Arbitrary.ltCap
#check @IU631Arbitrary.thinCap
#print axioms IU631Arbitrary.thinCap
#check @IU631Arbitrary.sizeEq
#print axioms IU631Arbitrary.sizeEq
#check @IU631Arbitrary.Best
#print axioms IU631Arbitrary.Best
#check @IU631Arbitrary.topTriple
#print axioms IU631Arbitrary.topTriple
#check @IU631Arbitrary.topTripleV
#print axioms IU631Arbitrary.topTripleV
#check @IU631Arbitrary.topTripleE
#print axioms IU631Arbitrary.topTripleE
#check @IU631Arbitrary.extendTop
#print axioms IU631Arbitrary.extendTop
#check @IU631Arbitrary.anchors
#print axioms IU631Arbitrary.anchors
#check @IU631Arbitrary.paddedU
#print axioms IU631Arbitrary.paddedU
#check @IU631Arbitrary.peel
#print axioms IU631Arbitrary.peel
#check @IU631Arbitrary.omegaAll
#print axioms IU631Arbitrary.omegaAll
#check @IU631Arbitrary.H
#print axioms IU631Arbitrary.H
#check @IU631Arbitrary.Test
#print axioms IU631Arbitrary.Test
#check @IU631Arbitrary.hWindow
#print axioms IU631Arbitrary.hWindow
#check @IU631Arbitrary.testRule
#print axioms IU631Arbitrary.testRule
#check @IU631Arbitrary.printed_products_6_3_1
#print axioms IU631Arbitrary.printed_products_6_3_1
#check @IU631Arbitrary.products_omega
#print axioms IU631Arbitrary.products_omega
