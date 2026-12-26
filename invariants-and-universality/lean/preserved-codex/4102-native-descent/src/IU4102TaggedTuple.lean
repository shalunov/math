import IU4102NaturalTagBank
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def TaggedField (J r n x u : V) : Prop :=
  ∃ p T, pair p r x ∧ val J p T ∧ val T n u

def taggedFieldF (J r n x u : Nat) : F :=
  ex <| ex <| both (pairF 1 (r+2) (x+2))
    (both (valF (J+2) 1 0) (valF 0 (n+2) (u+2)))

theorem taggedFieldS (s : Nat → V) (J r n x u : Nat) :
    sat (taggedFieldF J r n x u) s ↔ TaggedField (s J) (s r) (s n) (s x) (s u) := by
  simp only [taggedFieldF,TaggedField,exS,andS,pairS,valS,push]

theorem taggedFieldExists (H : ZF V) {w a C G K z J r n x : V}
    (ra : le r a) (nw : n ∈ w) (cx : row C r x)
    (hJ : fam J (RankedCode C a))
    (bank : ∀ p T, val J p T ↔ RankedCode C a p ∧ BankedNaturalTag w C G K z p T) :
    ∃ u, row C r u ∧ ∀ v, TaggedField J r n x v ↔ v = u := by
  obtain ⟨p,px⟩ := pairExists H r x
  obtain ⟨T,pT⟩ := total hJ ⟨r,x,ra,cx,px⟩
  obtain ⟨r',x',g,h,px',_,_,hT⟩ := ((bank p T).mp pT).2
  obtain ⟨e,e'⟩ := pairInj px' px
  subst r'; subst x'
  obtain ⟨u,nu⟩ := total hT.1 nw
  refine ⟨u,(typed hT.1 nu).2,fun v => ⟨?_,fun e => ⟨p,T,px,pT,e.symm ▸ nu⟩⟩⟩
  rintro ⟨q,S,qx,qS,sv⟩
  have e := pairEq H qx px
  subst q
  have e := unique hJ qS pT
  subst S
  exact unique hT.1 sv nu

structure NumberedTagReadout (w C E r J : V) : Prop where
  total : ∀ n x, n ∈ w → row C r x →
    ∃ u, row C r u ∧ ∀ v, TaggedField J r n x v ↔ v = u
  exactRead : ∀ n m x y u v, TaggedField J r n x u → TaggedField J r m y v →
    (rel E r u v ↔ n = m ∧ rel E r x y)

theorem actualTagReadout (H : ZF V) {w a L C E Q G K z J r : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) (ra : le r a)
    (zz : void z) (gG : fam G (fun r => le r a)) (gK : fam K (fun r => le r a))
    (tags : ∀ r g h, val G r g → val K r h → BinaryRankTags C E r g h)
    (hJ : fam J (RankedCode C a))
    (bank : ∀ p T, val J p T ↔ RankedCode C a p ∧ BankedNaturalTag w C G K z p T) :
    NumberedTagReadout w C E r J := by
  refine ⟨fun n x nw cx => taggedFieldExists H ra nw cx hJ bank,?_⟩
  rintro n m x y u v ⟨p,S,px,pS,nu⟩ ⟨q,T,qy,qT,mv⟩
  exact naturalTagBankValueExact H hw ha lad tw ra zz gG gK tags bank px qy pS qT nu mv

/-- Literal successor tuple slot. Slot 0 and every missing argument
are filled by the same separately tagged header. Actual arguments
read their numerical position with a positive tag. -/
def TupleSlot (J r z h A n u : V) : Prop :=
  (void n ∧ TaggedField J r z h u) ∨ ∃ k, succ k n ∧
    ((∃ x, val A k x ∧ TaggedField J r n x u) ∨
      ((¬ ∃ x, val A k x) ∧ TaggedField J r z h u))

def tupleSlotF (J r z h A n u : Nat) : F :=
  alt (both (voidF n) (taggedFieldF J r z h u)) <| ex <| both (succF 0 (n+1)) <|
    alt (ex (both (valF (A+2) 1 0) (taggedFieldF (J+2) (r+2) (n+2) 0 (u+2))))
      (both (.imp (ex (valF (A+2) 1 0)) .bot) (taggedFieldF (J+1) (r+1) (z+1) (h+1) (u+1)))

theorem tupleSlotS (s : Nat → V) (J r z h A n u : Nat) :
    sat (tupleSlotF J r z h A n u) s ↔ TupleSlot (s J) (s r) (s z) (s h) (s A) (s n) (s u) := by
  simp only [tupleSlotF,TupleSlot,orS,andS,voidS,taggedFieldS,exS,succS,sat,valS,push,Not]

def ActualTupleOutput (w C J r z h A T : V) : Prop :=
  RankedRoster w C r T ∧ ∀ n u, val T n u ↔ n ∈ w ∧ TupleSlot J r z h A n u

theorem actualTupleOutput (H : ZF V) {w C E J r z h A : V} {Dom : V → Prop}
    (hw : omega w) (zw : z ∈ w) (hc : row C r h) (tag : NumberedTagReadout w C E r J)
    (gA : graph A Dom (row C r)) :
    ∃ T, ActualTupleOutput w C J r z h A T := by
  obtain ⟨head,ht,eht⟩ := tag.total z h zw hc
  have one (n : V) (nw : n ∈ w) : ∃ u, row C r u ∧ ∀ t, TupleSlot J r z h A n t ↔ t = u := by
    rcases natCases H hw n nw with vn|⟨k,_,kn⟩
    · refine ⟨head,ht,fun t => ⟨?_,fun e => .inl ⟨vn,(eht t).mpr e⟩⟩⟩
      rintro (⟨_,o⟩|⟨k,s,_⟩)
      · exact (eht t).mp o
      · exact (vn k (succMem s)).elim
    · by_cases active : Dom k
      · obtain ⟨x,kx⟩ := total gA active
        obtain ⟨u,cu,eu⟩ := tag.total n x nw (typed gA kx).2
        refine ⟨u,cu,fun t => ⟨?_,fun e => .inr ⟨k,kn,.inl ⟨x,kx,(eu t).mpr e⟩⟩⟩⟩
        rintro (⟨v,_⟩|⟨k',s,⟨x',v,o⟩|⟨no,_⟩⟩)
        · exact (v k (succMem kn)).elim
        · have e := succUniq H s kn
          subst k'
          have e := unique gA v kx
          subst x'
          exact (eu t).mp o
        · have e := succUniq H s kn
          subst k'
          exact (no ⟨x,kx⟩).elim
      · have no : ¬ ∃ x, val A k x := fun ⟨_,kx⟩ => active (typed gA kx).1
        refine ⟨head,ht,fun t => ⟨?_,fun e => .inr ⟨k,kn,.inr ⟨no,(eht t).mpr e⟩⟩⟩⟩
        rintro (⟨v,_⟩|⟨k',s,⟨x,v,_⟩|⟨_,o⟩⟩)
        · exact (v k (succMem kn)).elim
        · have e := succUniq H s kn
          subst k'
          exact (active (typed gA v).1).elim
        · exact (eht t).mp o
  refine makeGraph H ⟨w,fun _ => Iff.rfl⟩ (TupleSlot J r z h A)
    (ex (both (pairF 1 2 0) (tupleSlotF 3 4 5 6 7 2 0)))
    (push J (push r (push z (push h fun _ => A))))
    (by intros; simp only [exS,andS,pairS,tupleSlotS,push])
    (fun n u nw t => by
      obtain ⟨v,cv,e⟩ := one n nw
      exact ((e u).mp t).symm ▸ cv)
    (fun n nw => by obtain ⟨u,_,e⟩ := one n nw; exact ⟨u,e⟩)

theorem tupleSlotCases {w C J r z h A T n u : V}
    (out : ActualTupleOutput w C J r z h A T) (nu : val T n u) :
    TaggedField J r z h u ∨ ∃ k x, succ k n ∧ val A k x ∧ TaggedField J r n x u := by
  rcases ((out.2 n u).mp nu).2 with ⟨_,t⟩|⟨k,s,⟨x,kx,t⟩|⟨_,t⟩⟩
  · exact .inl t
  · exact .inr ⟨k,x,s,kx,t⟩
  · exact .inl t

end IU4102.Native
