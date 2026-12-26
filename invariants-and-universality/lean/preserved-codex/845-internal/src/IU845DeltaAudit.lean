import IU845ProductHull
open IU845
#print IU845.Scope
#print IU845.FiniteLaw
#print IU845.RatioLawGoal
#print IU845.CountablyAdditive
#print IU845.NullSwapGoal
#print IU845.Strips
#print IU845.Window
#print IU845.Cover
#print IU845.ProductBorel
#check @IU845.Cover.completed_product
#print axioms IU845.ContainsBoxes
#print axioms IU845.ProductBorel
#print axioms IU845.ZF.sigmaSome
#print axioms IU845.Strips.productBorel
#print axioms IU845.InWindow
#print axioms IU845.Window.productBorel
#print axioms IU845.Cover.productHull
#print axioms IU845.Cover.completed_product
#print IU845.ErrorCoverGoal
#print IU845.Receiver844
#print IU845.ZeroOne845
#check @IU845.ratio_law
#check @IU845.normalized_countable
#check @IU845.normalize_positive_part
#check @IU845.representative_error_rows
#check @IU845.Strips.bound
#check @IU845.Window.bound
#check @IU845.Cover.swap
#check @IU845.covered_error
#print axioms IU845.ZF.bij
#print axioms IU845.ZF.eqc
#print axioms IU845.Equinum.sym
#print axioms IU845.Equinum.comp
#print axioms IU845.Equinum.split
#print axioms IU845.ZF.irrefl
#print axioms IU845.Equinum.cancel
#print axioms IU845.Equinum.empty
#print axioms IU845.ZF.finiteEq
#print axioms IU845.dAdd
#print axioms IU845.Add.comm
#print axioms IU845.Add.unique
#print axioms IU845.ZF.addEmpty
#print axioms IU845.Add.up
#print axioms IU845.ZF.plus
#print axioms IU845.ZF.prod
#print axioms IU845.Mul.unique
#print axioms IU845.ZF.mulEmpty
#print axioms IU845.Mul.up
#print axioms IU845.ZF.times
#print axioms IU845.Base
#print axioms IU845.N
#print axioms IU845.N.zero
#print axioms IU845.N.suc
#print axioms IU845.N.succ
#print axioms IU845.N.plus
#print axioms IU845.N.times
#print axioms IU845.N.az
#print axioms IU845.N.ac
#print axioms IU845.N.asu
#print axioms IU845.N.mz
#print axioms IU845.N.msu
#print axioms IU845.N.sone
#print axioms IU845.N.si
#print axioms IU845.N.ns
#print axioms IU845.N.ind
#print axioms IU845.N.Eval
#print axioms IU845.N.con
#print axioms IU845.N.var
#print axioms IU845.N.Eval.op
#print axioms IU845.N.Eval.add
#print axioms IU845.N.Eval.mul
#print axioms IU845.N.alg
#print axioms IU845.N.aa
#print axioms IU845.N.zm
#print axioms IU845.N.sm
#print axioms IU845.N.mc
#print axioms IU845.N.distrib
#print axioms IU845.N.ma
#print axioms IU845.N.mo
#print axioms IU845.N.tri
#print axioms IU845.N.cycle
#print axioms IU845.N.ir
#print axioms IU845.N.mem_lt
#print axioms IU845.N.nn
#print axioms IU845.N.ls
#print axioms IU845.N.lt_s
#print axioms IU845.N.sl
#print axioms IU845.N.pred
#print axioms IU845.N.existsAdd
#print axioms IU845.N.leAdd
#print axioms IU845.N.ltAdd
#print axioms IU845.N.addLt
#print axioms IU845.N.posMul
#print axioms IU845.N.mulLt
#print axioms IU845.positiveDen
#print axioms IU845.Den
#print axioms IU845.Fr
#print axioms IU845.Fr.pos
#print axioms IU845.Fr.eq
#print axioms IU845.Fr.inc
#print axioms IU845.Fr.common
#print axioms IU845.Fr.common3
#print axioms IU845.Fr.injective
#print axioms IU845.Fr.same
#print axioms IU845.Fr.le
#print axioms IU845.Fr.lt
#print axioms IU845.Fr.nn
#print axioms IU845.Fr.mp
#print axioms IU845.Fr.mulPos
#print axioms IU845.Fr.mult
#print axioms IU845.Fr.onePos
#print axioms IU845.Fr.quotient
#print axioms IU845.Fr.mid
#print axioms IU845.Code
#print axioms IU845.Has
#print axioms IU845.codeEx
#print axioms IU845.Fr.toOne
#print axioms IU845.Code.frac
#print axioms IU845.codeFrac
#print axioms IU845.Code.unique
#print axioms IU845.Code.below
#print axioms IU845.Code.less
#print axioms IU845.Code.sum
#print axioms IU845.Code.prod
#print axioms IU845.Code.positive
#print axioms IU845.Good
#print axioms IU845.Good.lt
#print axioms IU845.Good.round
#print axioms IU845.Good.mem
#print axioms IU845.Good.down
#print axioms IU845.Good.iff
#print axioms IU845.Good.some
#print axioms IU845.Fr.gap
#print axioms IU845.Fr.step
#print axioms IU845.Good.grid
#print axioms IU845.Lower
#print axioms IU845.Scale
#print axioms IU845.Good.noExpand
#print axioms IU845.Good.ratio
#print axioms IU845.Good.scaled
#print axioms IU845.Good.transfer
#print axioms IU845.Good.mon
#print axioms IU845.Good.eq
#print axioms IU845.Good.sub
#print axioms IU845.SumAt
#print axioms IU845.CutSum.sumAt
#print axioms IU845.SumAt.combine
#print axioms IU845.SumAt.cut
#print axioms IU845.Scale.combine
#print axioms IU845.Scale.out
#print axioms IU845.Scale.split
#print axioms IU845.Good.scaledZero
#print axioms IU845.Good.scaledAdd
#print axioms IU845.ratio_law
#print axioms IU845.normalize_positive_part
#print axioms IU845.BorelSequence
#print axioms IU845.SeqUnion
#print axioms IU845.Initial
#print axioms IU845.PairwiseDisjoint
#print axioms IU845.BorelSequence.union
#print axioms IU845.BorelSequence.initial
#print axioms IU845.Good.margin
#print axioms IU845.PartialGraph
#print axioms IU845.partial_graph
#print axioms IU845.partial_limit
#print axioms IU845.CountablyAdditive
#print axioms IU845.FiniteLaw.countable
#print axioms IU845.normalized_countable
#print axioms IU845.Priced
#print axioms IU845.priced_iff
#print axioms IU845.CutSum.subs
#print axioms IU845.Priced.add
#print axioms IU845.lawZero
#print axioms IU845.law_zero_test
#print axioms IU845.increasing_test
#print axioms IU845.priced_union
#print axioms IU845.Strips
#print axioms IU845.High
#print axioms IU845.Strips.sectionSet
#print axioms IU845.Strips.bound
#print axioms IU845.Window
#print axioms IU845.Appears
#print axioms IU845.Found
#print axioms IU845.Window.vertical
#print axioms IU845.Window.bound
#print axioms IU845.Threshold
#print axioms IU845.denom
#print axioms IU845.threshold
#print axioms IU845.thresholdPos
#print axioms IU845.thresholdOne
#print axioms IU845.thresholdAnti
#print axioms IU845.thresholdSmall
#print axioms IU845.thresholdEx
#print axioms IU845.Threshold.code
#print axioms IU845.Threshold.unique
#print axioms IU845.Cover
#print axioms IU845.Persistent
#print axioms IU845.Event
#print axioms IU845.Cover.persistentNull
#print axioms IU845.Cover.eventNull
#print axioms IU845.Cover.eventMono
#print axioms IU845.Cover.sectionInter
#print axioms IU845.Cover.swap
#print axioms IU845.ErrorCoverGoal
#print axioms IU845.covered_error

open Lean in
run_meta do
  let h := (← getEnv).header
  for m in h.moduleNames, d in h.moduleData do
    let names := d.imports.toList.map (fun i => toString i.module)
    IO.println ("IMPORT|" ++ toString m ++ "|" ++ String.intercalate "," names)
