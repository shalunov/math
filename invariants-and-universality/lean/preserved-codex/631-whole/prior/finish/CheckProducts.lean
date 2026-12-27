import IU631Products
set_option pp.universes true
set_option pp.proofs false
open IU631 IU823
example : ∀ (L : U) (Z : TransitiveZF L), AD L →
    ∀ (κ : Ordinal.{0}) (h : κ.toZFSet ∈ L), InitialIn Z h →
    ∀ n : ℕ, 3 ≤ n → ∀ b : Tag κ → ℕ, Case Z h n b →
      ((∃ w, Witness (X Z h) n (graph (X Z h)) w) ↔ ∃ f, Criterion Z h n b f) ∧
      ((∃ f, Criterion Z h n b f) → ∃ g, Witness (X Z h) n (bag (X Z h)) g) :=
  IU631.printed_products_6_3_1
#print IU631.ProductsSpec
#print IU631.Witness
#print IU631.Criterion
#print IU631.Case
#print IU631.Intervals
#print IU631.CofinalOmega
#print IU631.InitialIn
#print IU631.H
#print IU631.Good
#print IU631.Full
#print IU631.MapOn
#print IU631.X
#print IU631.Q
#print IU631.C
#print IU631.graph
#print IU631.bag
#print IU631.Ternary
#print IU823.AD
#print IU823.TransitiveZF
#print IU631Final.Positive
#print IU631Final.Sections
#print IU631Final.Palette.Win
#print IU631Final.Palette.query
#print IU631Final.Hom
#check @IU631FO.products_necessity_6_3_1
#print axioms IU631FO.products_necessity_6_3_1
#check @IU631.positiveTransfer
#print axioms IU631.positiveTransfer
#check @IU631.omegaCriterion
#print axioms IU631.omegaCriterion
#check @IU633FO.printed_rectangles_6_3_3
#print axioms IU633FO.printed_rectangles_6_3_3
#check @IU633FO.any_partition
#print axioms IU633FO.any_partition
#check @IU633FO.chanAD
#print axioms IU633FO.chanAD
#check @InvariantsUniversality.Chapter6.InternalJ.fixedJ
#print axioms InvariantsUniversality.Chapter6.InternalJ.fixedJ
#check @InvariantsUniversality.Chapter6.InternalJ.row_swap
#print axioms InvariantsUniversality.Chapter6.InternalJ.row_swap
#check @IU631Final.Chart.inside
#print axioms IU631Final.Chart.inside
#check @IU631Final.Chart.range
#print axioms IU631Final.Chart.range
#check @IU631Final.Chart.decode
#print axioms IU631Final.Chart.decode
#check @IU631Final.classOut
#print axioms IU631Final.classOut
#check @IU631Final.qo
#print axioms IU631Final.qo
#check @IU631Final.qj
#print axioms IU631Final.qj
#check @IU631Final.fullJ
#print axioms IU631Final.fullJ
#check @IU631Final.backJ
#print axioms IU631Final.backJ
#check @IU631Final.threeInj
#print axioms IU631Final.threeInj
#check @IU631Final.tripleOut
#print axioms IU631Final.tripleOut
#check @IU631Final.tripleIn
#print axioms IU631Final.tripleIn
#check @IU631Final.targetOut
#print axioms IU631Final.targetOut
#check @IU631Final.targetInj
#print axioms IU631Final.targetInj
#check @IU631Final.targetIff
#print axioms IU631Final.targetIff
#check @IU631Final.jEdge
#print axioms IU631Final.jEdge
#check @IU631Final.fixedMap
#print axioms IU631Final.fixedMap
#check @IU631Final.Chart.decode33
#print axioms IU631Final.Chart.decode33
#check @IU631Final.Chart.encode33
#print axioms IU631Final.Chart.encode33
#check @IU631Final.represents
#print axioms IU631Final.represents
#check @IU631Final.classCross
#print axioms IU631Final.classCross
#check @IU631Final.tagMem
#print axioms IU631Final.tagMem
#check @IU631Final.tagLess
#print axioms IU631Final.tagLess
#check @IU631Final.transO
#print axioms IU631Final.transO
#check @IU631Final.tagOrd
#print axioms IU631Final.tagOrd
#check @IU631Final.tagCard
#print axioms IU631Final.tagCard
#check @IU631Final.tagBig
#print axioms IU631Final.tagBig
#check @IU631Final.fromCof
#print axioms IU631Final.fromCof
#check @IU631Final.partition
#print axioms IU631Final.partition
#check @IU631Final.common
#print axioms IU631Final.common
#check @IU631Final.sectionsPositive
#print axioms IU631Final.sectionsPositive
#check @IU631Final.pairLaw
#print axioms IU631Final.pairLaw
#check @IU631Final.other
#print axioms IU631Final.other
#check @IU631Final.imageFull
#print axioms IU631Final.imageFull
#check @IU631Final.thin
#print axioms IU631Final.thin
#check @IU631Final.mono
#print axioms IU631Final.mono
#check @IU631Final.whole
#print axioms IU631Final.whole
#check @IU631Final.index_eq
#print axioms IU631Final.index_eq
#check @IU631Final.indexInj
#print axioms IU631Final.indexInj
#check @IU631Final.term
#print axioms IU631Final.term
#check @IU631Final.omegaSlice
#print axioms IU631Final.omegaSlice
#check @IU631Final.pads
#print axioms IU631Final.pads
#check @IU631Final.bounded
#print axioms IU631Final.bounded
#check @IU631Final.valInj
#print axioms IU631Final.valInj
#check @IU631Final.digit_eq
#print axioms IU631Final.digit_eq
#check @IU631Final.signalInj
#print axioms IU631Final.signalInj
#check @IU631Final.signalV
#print axioms IU631Final.signalV
#check @IU631Final.palette
#print axioms IU631Final.palette
#check @IU631Final.Palette.unique
#print axioms IU631Final.Palette.unique
#check @IU631Final.Palette.same
#print axioms IU631Final.Palette.same
#check @IU631Final.Palette.queryV
#print axioms IU631Final.Palette.queryV
#check @IU631Final.Palette.winD
#print axioms IU631Final.Palette.winD
#check @IU631Final.Palette.realize
#print axioms IU631Final.Palette.realize
#check @IU631Final.Palette.bound
#print axioms IU631Final.Palette.bound
#check @IU631Final.Palette.onlyTop
#print axioms IU631Final.Palette.onlyTop
#check @IU631Final.Palette.finiteHit
#print axioms IU631Final.Palette.finiteHit
#check @IU631Final.countablePositive
#print axioms IU631Final.countablePositive
#check @IU631.printed_products_6_3_1
#print axioms IU631.printed_products_6_3_1
#check @IU631Final.Chart
#print axioms IU631Final.Chart
#check @IU631Final.Chart.direct
#print axioms IU631Final.Chart.direct
#check @IU631Final.qc
#print axioms IU631Final.qc
#check @IU631Final.QChart
#print axioms IU631Final.QChart
#check @IU631Final.toThree
#print axioms IU631Final.toThree
#check @IU631Final.target
#print axioms IU631Final.target
#check @IU631Final.Chart.prod
#print axioms IU631Final.Chart.prod
#check @IU631Final.rep
#print axioms IU631Final.rep
#check @IU631Final.graphChart
#print axioms IU631Final.graphChart
#check @IU631Final.Sections
#print axioms IU631Final.Sections
#check @IU631Final.Positive
#print axioms IU631Final.Positive
#check @IU631Final.PairQ
#print axioms IU631Final.PairQ
#check @IU631Final.Hom
#print axioms IU631Final.Hom
#check @IU631Final.XO
#print axioms IU631Final.XO
#check @IU631Final.Point
#print axioms IU631Final.Point
#check @IU631Final.index
#print axioms IU631Final.index
#check @IU631Final.Color
#print axioms IU631Final.Color
#check @IU631Final.Values
#print axioms IU631Final.Values
#check @IU631Final.Three
#print axioms IU631Final.Three
#check @IU631Final.digit
#print axioms IU631Final.digit
#check @IU631Final.signal
#print axioms IU631Final.signal
#check @IU631Final.Palette
#print axioms IU631Final.Palette
#check @IU631Final.Palette.query
#print axioms IU631Final.Palette.query
#check @IU631Final.Palette.Win
#print axioms IU631Final.Palette.Win
#check @IU631Final.Palette.sample
#print axioms IU631Final.Palette.sample
