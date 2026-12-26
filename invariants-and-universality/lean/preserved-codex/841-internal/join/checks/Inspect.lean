import IU841Choice
import IU841ZeroColumn

set_option pp.proofs false
set_option pp.universes true
set_option pp.maxSteps 1000000
#print IU841.Data.Inputs
#print IU841.Data.ZF
#print IU841.Data.AD
#print IU841.Data.law
#print IU841.Data.represented
#print IU841.Data.largest
#print IU841.Link.PositivePart
#print IU841.Data.noHit
#print IU841.Data.positive
#print IU841.Data.Protected
#print IU841.Data.TapeAnalysis
#print IU841.Data.SquareAnalysis
#print IU841.Data.Integration
#print IU841.Data.FiniteOps
#print IU841.Data.openMap
#print IU841.Data.Numeric
#print IU841.Data.Addition
#print IU841.Data.Regularity
#print IU841.Data.geometric
#print IU841.Data.evenOdd
#print IU841.Data.chooseCodes
#print IU841.Data.fair
#print IU841.Link.matchCut
#print IU841.Link.Coupled
#check @IU841.Link.eDef
#print axioms IU841.Link.eDef
#check @IU841.Link.memDef
#print axioms IU841.Link.memDef
#check @IU841.Link.scheme
#print axioms IU841.Link.scheme
#check @IU841.Link.zf842
#print axioms IU841.Link.zf842
#check @IU841.Link.zf822
#print axioms IU841.Link.zf822
#check @IU841.Link.omega822
#print axioms IU841.Link.omega822
#check @IU841.Link.hist822
#print axioms IU841.Link.hist822
#check @IU841.Link.binary822
#print axioms IU841.Link.binary822
#check @IU841.Link.graph822
#print axioms IU841.Link.graph822
#check @IU841.Link.strategy822
#print axioms IU841.Link.strategy822
#check @IU841.Link.ad822
#print axioms IU841.Link.ad822
#check @IU841.Link.ad842
#print axioms IU841.Link.ad842
#check @IU841.Link.quotient842
#print axioms IU841.Link.quotient842
#check @IU841.Link.chart
#print axioms IU841.Link.chart
#check @IU841.Link.borF
#print axioms IU841.Link.borF
#check @IU841.Link.borG
#print axioms IU841.Link.borG
#check @IU841.Link.compactF
#print axioms IU841.Link.compactF
#check @IU841.Link.imageF
#print axioms IU841.Link.imageF
#check @IU841.Link.lawF
#print axioms IU841.Link.lawF
#check @IU841.Link.lawG
#print axioms IU841.Link.lawG
#check @IU841.Link.rep842
#print axioms IU841.Link.rep842
#check @IU841.Link.comparison842
#print axioms IU841.Link.comparison842
#check @IU841.Link.matchIff
#print axioms IU841.Link.matchIff
#check @IU841.Link.matchOrder
#print axioms IU841.Link.matchOrder
#check @IU841.Link.matchPlus
#print axioms IU841.Link.matchPlus
#check @IU841.Link.toCuts
#print axioms IU841.Link.toCuts
#check @IU841.Link.fromCuts
#print axioms IU841.Link.fromCuts
#check @IU841.Link.Coupled.law
#print axioms IU841.Link.Coupled.law
#check @IU841.Link.Coupled.prob
#print axioms IU841.Link.Coupled.prob
#check @IU841.Link.Coupled.order
#print axioms IU841.Link.Coupled.order
#check @IU841.Link.Coupled.rep
#print axioms IU841.Link.Coupled.rep
#check @IU841.Link.comparison
#print axioms IU841.Link.comparison
#check @IU841.Link.compactAvoidance
#print axioms IU841.Link.compactAvoidance
#check @IU841.Link.bor822
#print axioms IU841.Link.bor822
#check @IU841.Link.coinLaw
#print axioms IU841.Link.coinLaw
#check @IU841.Link.coinProb
#print axioms IU841.Link.coinProb
#check @IU841.Link.rationalGrid
#print axioms IU841.Link.rationalGrid
#check @IU841.Link.coinCompletion
#print axioms IU841.Link.coinCompletion
#check @IU841.Link.fair
#print axioms IU841.Link.fair
#check @IU841.Link.epsilons
#print axioms IU841.Link.epsilons
#check @IU841.Link.chooseCodes
#print axioms IU841.Link.chooseCodes
#check @IU841.Link.split
#print axioms IU841.Link.split
#check @IU841.Link.completion
#print axioms IU841.Link.completion
#check @IU841.Link.regularity
#print axioms IU841.Link.regularity
#check @IU841.Link.numeric
#print axioms IU841.Link.numeric
#check @IU841.Link.addition
#print axioms IU841.Link.addition
#check @IU841.Link.budgets
#print axioms IU841.Link.budgets
#check @IU841.Link.ideals
#print axioms IU841.Link.ideals
#check @IU841.Link.verticalNull
#print axioms IU841.Link.verticalNull
#check @IU841.Link.countableNull
#print axioms IU841.Link.countableNull
#check @IU841.Link.colZero
#print axioms IU841.Link.colZero
#check @IU841.Link.restrict
#print axioms IU841.Link.restrict
#check @IU841.Link.subtract
#print axioms IU841.Link.subtract
#check @IU841.Link.scaleRep
#print axioms IU841.Link.scaleRep
#check @IU841.Link.scaleMono
#print axioms IU841.Link.scaleMono
#check @IU841.Link.addRep
#print axioms IU841.Link.addRep
#check @IU841.Link.sameMass
#print axioms IU841.Link.sameMass
#check @IU841.Link.sumMono
#print axioms IU841.Link.sumMono
#check @IU841.Link.cancel
#print axioms IU841.Link.cancel
#check @IU841.Link.numZero
#print axioms IU841.Link.numZero
#check @IU841.Link.unitBound
#print axioms IU841.Link.unitBound

open FirstOrder IU841 IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K L : M}

-- Type compatibility checks only. No instance is provided for the §8.4.4 field.
example (h : d.Inputs K) (part : PositivePart d L) : d.Protected L :=
  ⟨comparison h, part⟩
example (pr : d.Protected L) : PositivePart d L := pr.positivePart

example (h : d.Inputs K)
    (norm : ∀ P, d.finite P → d.positive P →
      ∃ τ n B, d.prob d.Y τ ∧ d.ac P τ ∧ d.N n ∧ d.finite B ∧
      d.shrunk n τ B ∧ below B P) : d.FiniteOps :=
  ⟨Link.restrict h,subtract h,norm,scaleRep h,scaleMono h,addRep h,sameMass h,
    sumMono h,cancel h,fun _ => numZero h⟩

