import IU4102BandRecoding
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101Fusion
universe u
attribute [local instance] IU4101Fusion.instMem

/-- The fixed original presentation works for every target tower.
Both bounds on intervals are attained in the injection order. For each
legal family the same injection and cuts work for all subfamilies. -/
theorem simultaneousIntervals {M : Model.{u}} (s : Setting M) (ad : AD M.omega) :
    (∃ L, ladder M.omega s.P.a L) ∧
    ∀ L, ladder M.omega s.P.a L →
      (∃ C E Q, tower M.omega s.P.a L C E Q) ∧
      ∀ C E Q, tower M.omega s.P.a L C E Q →
      ∃ P q, Presentation M.omega s.P.X s.P.O s.J s.P.a Q P q ∧
        PrefixGeometry Q s.P.a P ∧ Attained Q P s.P.a ∧
        (∀ u v d, ord u → ord v → le u s.P.a → le v s.P.a → tail u v d →
          (∀ A, cls (row Q s.P.a) (meet P u) A → emb (cls (el A) (meet P v)) (row Q d)) ∧
          ∃ A, cls (row Q s.P.a) (meet P u) A ∧ emb (row Q d) (cls (el A) (meet P v))) ∧
        ∀ θ R, ord θ → rules R θ →
          (∀ K, legal Q s.P.a θ R K → ∃ j m,
            CutPullback Q s.P.a P θ K j m ∧ adm Q s.P.a θ R j ∧
            (∀ S u, sub S θ → sup j S u → ∀ x y b c, val m x b → val m y c →
              (meet K S b c ↔ meet P u x y)) ∧
            ∀ U, sub U θ → ∃ u d,
              sup j U u ∧ tail u s.P.a d ∧ carries Q s.P.a K U (row Q d)) ∧
          ∀ U, sub U θ → bounds Q s.P.a θ R U :=
  publishedFromPairRecoding s ad (IU4102Physical.pairRecoding s ad)

end IU4102.Native

namespace IU4102
universe u

/-- §4.10.2, Conditional restrictions under determinacy, tf:adconditional.
This is the original membership-language statement, with no extra premise. -/
theorem conditionalRestrictions (V : Type u) [Membership V V] : statement V :=
  Native.printedFromPairRecoding IU4102Physical.pairRecoding

#check (conditionalRestrictions : ∀ (V : Type u) [Membership V V], statement V)
#print axioms Native.simultaneousIntervals
#print axioms conditionalRestrictions
end IU4102
