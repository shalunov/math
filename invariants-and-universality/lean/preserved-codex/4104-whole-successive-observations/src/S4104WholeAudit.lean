import S4104Whole

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
set_option pp.universes true
open IU4102 IU4103 IU4101 IU4102.Native IU4104.Successive
universe u
variable {V : Type u} [Membership V V]

/- Check the entire conclusion by conversion. In the second implication
Z is quantified after the actual prefix class, and the left quotient
uses all binary tapes modulo agreement from an internal natural on. -/
#check (successiveObservations V :
  ZF V → ∀ w : V, omega w → AD w →
    ∀ a : V, ord a → ¬void a → emb (el a) (el w) →
      (∃ L : V, ladder w a L) ∧ ∀ L : V, ladder w a L →
        (∃ C E Q : V, tower w a L C E Q) ∧
        ∀ C E Q : V, tower w a L C E Q →
        ∀ θ K : V, ord θ → Observations Q a θ K →
        ∀ z o : V, void z → succ z o →
        ((∀ i : V, i ∈ θ → ∀ A : V, cls (row Q a) (meet K i) A →
              ¬emb (row Q o) (cls (el A) (rel K i))) →
           ∃ A, cls (row Q a) (meet K θ) A ∧
             ∃ f, graph f (row Q a) (el A) ∧ inj f ∧ onto f (el A)) ∧
        ((∀ i : V, i ∈ θ → ∀ A : V, cls (row Q a) (meet K i) A →
             ∃ Z : V, emb (cls (el A) (rel K i)) (el Z) ∧
               ¬emb (cls (fun x => graph x (el w) Bits)
                 (fun x y => ∃ k, k ∈ w ∧ ∀ i, i ∈ w → i ∉ k →
                   ∀ b, val x i b ↔ val y i b)) (el Z)) →
           ∃ A, cls (row Q a) (meet K θ) A ∧
             ∃ f, graph f (row Q a) (el A) ∧ inj f ∧ onto f (el A)))

#print IU4104.Successive.successiveObservations
#print IU4104.Successive.settingHardware
#print IU4104.Successive.Printed
#print IU4102.ZF
#print IU4102.omega
#print IU4102.AD
#print IU4102.ladder
#print IU4102.tower
#print IU4102.graph
#print IU4102.emb
#print IU4102.meet
#print IU4102.cls
#print IU4104.Successive.Observations
#print IU4104.Successive.Restricted
#print IU4104.Successive.NoNext
#print IU4104.Successive.Joint
#print IU4104.Successive.Both
#print IU4104.Successive.LocalBounds
#print Bits
#print IU4104.Successive.RealTape
#print IU4104.Successive.Ezero
#print IU4104.Successive.Orbit
#check IU4104.Successive.firstPositiveObstruction
#check IU4104.Successive.cutSuccessor
#check IU4104.Successive.cutLimit
#check IU4104.Successive.allZero
#check IU4104.Successive.vanishingCuts
#check IU4104.Successive.classFromImage
#check IU4104.Successive.finiteChangesIntoOne
#check IU4104.Successive.sufficientCondition
#print axioms IU4104.Successive.settingHardware
#print axioms IU4104.Successive.successiveObservations
#print axioms IU4104.Successive.Printed
#print axioms IU4104.Successive.Hardware.onLadder
#print axioms IU4104.Successive.Carrier.assign
#print axioms IU4104.Successive.classPairsFromRecoding
#print axioms IU4104.Successive.conditionalOnReturnedCuts
#print axioms IU4104.Successive.bothAfterPullback
#print axioms IU4104.Successive.firstPositiveObstruction
#print axioms IU4104.Successive.allZero
#print axioms IU4104.Successive.classFromImage
#print axioms IU4104.Successive.finiteChangesIntoOne
#print axioms IU4104.Successive.sufficientCondition
