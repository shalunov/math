import IU4102AddressLabelSets
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def EvaluatedMatch (B E i D U : V) : Prop :=
  ∃ J K f g, val B D J ∧ val B U K ∧ val J i f ∧ val K i g ∧
    hit E i f g ∧ hit E i g f

theorem computedAgreement (H : ZF V) {w a L C E Q W A G K M P X B F' i D U : V}
    (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (eb : ∀ D J, val B D J ↔ D ∈ X ∧ RawEvaluation w C a L W A G K M P D J)
    (hF : RankLabels X a F')
    (eF : ∀ i f, val F' i f ↔ i ∈ a ∧ ComputedLabelRow X B C E i f)
    (ia : i ∈ a) :
    LabelAgree F' i D U ↔ EvaluatedMatch B E i D U := by
  constructor
  · rintro ⟨S,⟨f,fi,dS⟩,⟨g,gi,uS⟩⟩
    obtain ⟨_,J,x,BJ,Jx,hx⟩ := (((eF i f).mp fi).2.2 D S).mp dS
    obtain ⟨_,K',y,BK,Ky,hy⟩ := (((eF i g).mp gi).2.2 U S).mp uS
    have dj := ((eb D J).mp BJ).2
    have uk := ((eb U K').mp BK).2
    have rx := (dj.2 i x ia Jx).choose_spec.2.1
    have ry := (uk.2 i y ia Ky).choose_spec.2.1
    exact ⟨J,K',x,y,BJ,BK,Jx,Ky,(rosterLabelSetReflect H ha lad tw (.inl ia) ry rx hx hy).mp rfl⟩
  · rintro ⟨J,K',x,y,BJ,BK,Jx,Ky,e⟩
    have ⟨dX,dj⟩ := (eb D J).mp BJ
    have ⟨uX,uk⟩ := (eb U K').mp BK
    have rx := (dj.2 i x ia Jx).choose_spec.2.1
    have ry := (uk.2 i y ia Ky).choose_spec.2.1
    obtain ⟨S,es⟩ := rosterLabelSetExists H rx (rowSet tw.1 (.inl ia))
    obtain ⟨T,et⟩ := rosterLabelSetExists H ry (rowSet tw.1 (.inl ia))
    have hx := (es S).mpr rfl
    have hy := (et T).mpr rfl
    have st := (rosterLabelSetReflect H ha lad tw (.inl ia) ry rx hx hy).mpr e
    subst T
    obtain ⟨f,fi⟩ := total hF.1 ia
    have ef := ((eF i f).mp fi).2.2
    exact ⟨S,⟨f,fi,(ef D S).mpr ⟨dX,J,x,BJ,Jx,hx⟩⟩,f,fi,
      (ef U S).mpr ⟨uX,K',y,BK,Ky,hy⟩⟩

/-- The full physical raw-product quotient on the fixed supplied layout,
with each class and each rank match evaluated on the actual row codes.
The comparison with the separate canonical Q_a tower row is not assumed. -/
theorem actualEvaluatedRawQuotient (H : ZF V) {w a L C E Q W P : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (lay : RawAddressLayout w a L W P) :
    ∃ X A G K M B F' R Y p,
      (∀ D, D ∈ X ↔ RawAddressData w a D) ∧
      fam B (el X) ∧ (∀ D J, val B D J ↔ D ∈ X ∧ RawEvaluation w C a L W A G K M P D J) ∧
      RankLabels X a F' ∧ (∀ i f, val F' i f ↔ i ∈ a ∧ ComputedLabelRow X B C E i f) ∧
      fam R (el a) ∧ LabelQuotient X Y a F' p ∧
      (∀ i D U, i ∈ a → (rel R i D U ↔ D ∈ X ∧ U ∈ X ∧ EvaluatedMatch B E i D U)) ∧
      (∀ z, z ∈ Y ↔ cls (el X) (meet R a) z) ∧
      ∀ D Z, val p D Z → ∀ U, U ∈ Z ↔ U ∈ X ∧ ∀ i, i ∈ a → EvaluatedMatch B E i D U := by
  obtain ⟨X,hX⟩ := rawAddressProduct H hw (a := a)
  obtain ⟨A,G,K,M,B,hb,eb⟩ := actualEvaluationBank H hw ha lad tw lay
    (fun D hx => (hX D).mp hx)
  obtain ⟨F',hF,eF⟩ := actualRankLabels H tw hb eb
  obtain ⟨R,Y,p,hR,hp,er,ey,ep⟩ := rawQuotient H hF
  have agree (i D U : V) (ia : i ∈ a) :=
    computedAgreement H ha lad tw eb hF eF (D := D) (U := U) ia
  refine ⟨X,A,G,K,M,B,F',R,Y,p,hX,hb,eb,hF,eF,hR,hp,?_,ey,?_⟩
  · intro i D U ia
    exact (er i D U ia).trans (and_congr_right fun _ => and_congr_right fun _ => agree i D U ia)
  · intro D Z dZ U
    exact (ep D Z dZ U).trans (and_congr_right fun _ => ⟨fun d i ia => (agree i D U ia).mp (d i ia),
      fun d i ia => (agree i D U ia).mpr (d i ia)⟩)

end IU4102.Native
