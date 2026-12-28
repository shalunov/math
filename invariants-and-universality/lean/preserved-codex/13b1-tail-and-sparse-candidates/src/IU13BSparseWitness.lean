import IU13BSparseUp

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

theorem echo (o : Ordered M C E) (h : Step M E R p a b) :
    Echo M E (M.power C) R p a b := by
  intro q x j d
  apply demand o
  · obtain ⟨φ,z,_⟩ := upAnswer M 1 2 3 4 0
    exact ⟨φ,push E (push R (push x (M.env b))),fun i => (z (push i (push E (push R (push x (M.env b)))))).symm⟩
  intro u m
  obtain ⟨v,l,n⟩ := d
  obtain ⟨r,y,g,k,z⟩ := h u x (o.2.2 _ _ _ m j) ⟨v,o.2.2 _ _ _ m l,n⟩
  exact ⟨r,g,y,k,z⟩

theorem mirrors (o : Ordered M C E) :
    Affirms M E (M.power C) p a b ↔ Belongs M E p a b := by
  constructor
  · rintro ⟨y,e,R,w,k⟩
    exact ⟨y,e,R,w,fun q x z f v => (k q x z f v).imp (echo_step o) (echo_step o)⟩
  rintro ⟨y,e,R,w,k⟩
  exact ⟨y,e,R,w,fun q x z f v => (k q x z f v).imp (echo o) (echo o)⟩

theorem split (o : Ordered M C E) :
    Splits M E (M.power C) R ↔ Separates M E R := by
  constructor
  · intro k p a b h v q l
    obtain ⟨X,_,m,u⟩ := k p a b h v
    obtain ⟨r,s,z⟩ := m q l
    rcases u r z with ⟨x,t,f⟩|⟨x,t,f⟩
    · exact .inl ⟨r,x,s,t,f⟩
    exact .inr ⟨r,x,s,t,f⟩
  intro k p a b h v
  apply demand o
  · obtain ⟨φ,z,_⟩ := (upExcept M 1 2 3 4 0).either (upExcept M 1 2 4 3 0)
    exact ⟨φ,push E (push R (push a (M.env b))),fun i => (z (push i (push E (push R (push a (M.env b)))))).symm⟩
  intro q l
  rcases k p a b h v q l with ⟨r,x,s,t,f⟩|⟨r,x,s,t,f⟩
  · exact ⟨r,s,.inl ⟨x,t,f⟩⟩
  exact ⟨r,s,.inr ⟨x,t,f⟩⟩

theorem assertion (o : Ordered M C E) (yes : Bool) :
    Assertion M yes E (M.power C) p a b ↔ Verdict M yes E p a b := by
  cases yes
  · exact exists_congr fun _ => and_congr (split o) Iff.rfl
  exact mirrors o

theorem evidence (o : Ordered M C E) (yes : Bool) :
    Evidence M yes C E (M.power C) r K f U b x y t ↔ Record M yes C E r K f U b x y t := by
  unfold Evidence Certificate.Record
  simp only [mirrors o,assertion o]

end IU13B1.Sparse
