import IU4102TaggedTuple
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def TupleFieldMatch (E r A B : V) : Prop :=
  ∀ k x, val A k x → ∃ y, val B k y ∧ rel E r x y

theorem actualTupleInclusion (H : ZF V)
    {w C E J r z h h' A B T S : V} {DA DB : V → Prop}
    (hw : omega w) (zw : z ∈ w) (zz : void z)
    (tag : NumberedTagReadout w C E r J) (ch : row C r h) (dh : row C r h')
    (gA : graph A DA (row C r)) (gB : graph B DB (row C r)) (dw : ∀ k, DA k → k ∈ w)
    (left : ActualTupleOutput w C J r z h A T) (right : ActualTupleOutput w C J r z h' B S) :
    CodeInclusion E r T S ↔ rel E r h h' ∧ TupleFieldMatch E r A B := by
  obtain ⟨head,ch',eh⟩ := tag.total z h zw ch
  obtain ⟨head',dh',eh'⟩ := tag.total z h' zw dh
  have l0 := (left.2 z head).mpr ⟨zw,.inl ⟨zz,(eh head).mpr rfl⟩⟩
  have r0 := (right.2 z head').mpr ⟨zw,.inl ⟨zz,(eh' head').mpr rfl⟩⟩
  constructor
  · intro incl
    refine ⟨?_,?_⟩
    · obtain ⟨m,v,mv,hv⟩ := incl z head l0
      rcases tupleSlotCases right mv with th|⟨k,y,km,_,ty⟩
      · exact ((tag.exactRead z z h h' head v ((eh head).mpr rfl) th).mp hv).2
      · have e := ((tag.exactRead z m h y head v ((eh head).mpr rfl) ty).mp hv).1
        exact (zz k (e.symm ▸ succMem km)).elim
    · intro k x kx
      obtain ⟨n,nw,kn⟩ := hw.1.2 k (dw k (typed gA kx).1)
      obtain ⟨u,_,tu⟩ := tag.total n x nw (typed gA kx).2
      have nu := (left.2 n u).mpr ⟨nw,.inr ⟨k,kn,.inl ⟨x,kx,(tu u).mpr rfl⟩⟩⟩
      obtain ⟨m,v,mv,uv⟩ := incl n u nu
      rcases tupleSlotCases right mv with th|⟨l,y,lm,ly,ty⟩
      · have e := ((tag.exactRead n z x h' u v ((tu u).mpr rfl) th).mp uv).1
        exact (zz k (e ▸ succMem kn)).elim
      · obtain ⟨e,xy⟩ := (tag.exactRead n m x y u v ((tu u).mpr rfl) ty).mp uv
        subst m
        have e := succUniq H lm kn
        subst l
        exact ⟨y,ly,xy⟩
  · rintro ⟨hh,match'⟩ n u nu
    rcases tupleSlotCases left nu with th|⟨k,x,kn,kx,tx⟩
    · exact ⟨z,head',r0,(tag.exactRead z z h h' u head' th ((eh' head').mpr rfl)).mpr ⟨rfl,hh⟩⟩
    · obtain ⟨y,ky,xy⟩ := match' k x kx
      have nw := (typed left.1 nu).1
      obtain ⟨v,_,tv⟩ := tag.total n y nw (typed gB ky).2
      exact ⟨n,v,(right.2 n v).mpr ⟨nw,.inr ⟨k,kn,.inl ⟨y,ky,(tv v).mpr rfl⟩⟩⟩,
        (tag.exactRead n n x y u v tx ((tv v).mpr rfl)).mpr ⟨rfl,xy⟩⟩

/-- Exact original successor comparison of packed records: header
and arity/position/argument class are all recovered. It also gives
the two separate inclusion directions when the argument domains
differ, rather than only a conclusion for tuple equality. -/
theorem actualTupleKernel (H : ZF V)
    {w a L C E Q J i r z h h' A B T S : V} {DA DB : V → Prop}
    (hw : omega w) (zw : z ∈ w) (zz : void z)
    (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) (ia : le i a) (si : succ r i)
    (tag : NumberedTagReadout w C E r J) (ch : row C r h) (dh : row C r h')
    (gA : graph A DA (row C r)) (gB : graph B DB (row C r))
    (da : ∀ k, DA k → k ∈ w) (db : ∀ k, DB k → k ∈ w)
    (left : ActualTupleOutput w C J r z h A T) (right : ActualTupleOutput w C J r z h' B S) :
    rel E i T S ↔ rel E r h h' ∧ TupleFieldMatch E r A B ∧ TupleFieldMatch E r B A := by
  refine (successorRosterKernel H tw ia si left.1 right.1).trans ⟨?_,?_⟩
  · rintro ⟨l,s⟩
    obtain ⟨hh,t⟩ := (actualTupleInclusion H hw zw zz tag ch dh gA gB da left right).mp l
    exact ⟨hh,t,((actualTupleInclusion H hw zw zz tag dh ch gB gA db right left).mp s).2⟩
  · rintro ⟨hh,ab,ba⟩
    have ra : le r a := .inl (subOfLe ha ia r (succMem si))
    have rh := (towerEquiv H tw lad ha ra).2.1 h h' hh
    exact ⟨(actualTupleInclusion H hw zw zz tag ch dh gA gB da left right).mpr ⟨hh,ab⟩,
      (actualTupleInclusion H hw zw zz tag dh ch gB gA db right left).mpr ⟨rh,ba⟩⟩

end IU4102.Native
