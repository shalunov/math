import IU4101ChartRawCriterion
import IU4102GlobalClasses
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101Fusion
universe u
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

/-- The original carrier is fixed before choosing any target ladder.
On each target there is one presentation for every observer family.
Its interval sizes are attained, and each legal family gets one
admissible vector and one injection working for all subfamilies. -/
theorem publishedFromPairRecoding {M : Model.{u}} (s : Setting M) (ad : AD M.omega)
    (pairs : PairRecoding M.omega s.P.a s.P.X s.P.O s.J s.B s.E) :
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
          ∀ U, sub U θ → bounds Q s.P.a θ R U := by
  have H := s.P.H
  have hw := s.P.hw
  have ha := s.trees.height
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  have sim := (diag.pairCriterion H hw ha s.trees.ladders s.tower).mp pairs
  refine ⟨⟨s.L,s.trees.ladders⟩,?_⟩
  intro L lad
  refine ⟨towerExists H hw ha lad,?_⟩
  intro C E Q tw
  obtain ⟨P,q,G,lo,pres⟩ := IU4101Chart.original_geometry s ad lad tw
  refine ⟨P,q,pres,G,lo,?_,?_⟩
  · intro u v d ou ov ua va td
    exact ⟨fun _ => intervalUpper H ha tw G ou ov (subOfLe ha ua) (subOfLe ha va) td,
      attainedEither H ha tw G lo ou ov ua va td⟩
  intro θ R ht hr
  refine ⟨?_,fun _ hu => boundsFromActualGeometry H hw ha lad tw hr ht hu G lo pres sim⟩
  intro K leg
  have dom := rowSet tw.2.2.1 (show le s.P.a s.P.a from .inr rfl)
  obtain ⟨j,m,pull⟩ := commonDescent H G pres sim ht leg dom
  have move : PreservesClasses Q s.P.a P θ K j m :=
    ⟨pull.1,pull.2.1,pull.2.2.1,fun _ _ hs ju _ _ _ _ xb yc => (pullbackMeet pull hs ju xb yc).mpr⟩
  exact ⟨j,m,pull,admissibleFromPullback H ha tw G lo hr leg pull,
    fun _ _ hs ju _ _ _ _ xb yc => pullbackMeet pull hs ju xb yc,
    move.allTails H ha dom G lo⟩

/-- Section 4.10.2 in the public statement's own membership structure.
The sole input is the pair recoding producer in the original basis. -/
theorem printedFromPairRecoding {V : Type u} [Membership V V]
    (produce : ∀ {M : Model.{u}} (s : Setting M), AD M.omega →
      PairRecoding M.omega s.P.a s.P.X s.P.O s.J s.B s.E) :
    IU4102.statement V := by
  intro H w hw ad a ha pa cnt
  let M := IU4101ModelInlet.ofZF H hw
  obtain ⟨s,eq⟩ := IU4101Chart.setting_exists (M := M) H hw ad ha pa cnt
  rw [← eq]
  obtain ⟨exist,allL⟩ := publishedFromPairRecoding s ad (produce s ad)
  refine ⟨exist,?_⟩
  intro L lad
  obtain ⟨hasTower,allQ⟩ := allL L lad
  refine ⟨hasTower,?_⟩
  intro C E Q tw θ R U ht hr hu
  obtain ⟨_,_,_,_,_,_,applyRules⟩ := allQ C E Q tw
  exact (applyRules θ R ht hr).2 U hu

#print axioms publishedFromPairRecoding
#print axioms printedFromPairRecoding
end IU4102.Native
