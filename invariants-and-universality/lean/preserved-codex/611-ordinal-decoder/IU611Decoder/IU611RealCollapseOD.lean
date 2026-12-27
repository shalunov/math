import IU611PureRelations

/-! Ordinal definability from a single set of ordinals for every element of a real-surjective transitive set, directly from AD⁺. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

theorem membershipFold (ht : M.isTrans t) (m : M.Map f c t) (o : M.Onto f c t) :
    ∃ r, Square M r c ∧ Fold M c r f := by
  let R := fun x y => ∃ i j, M.atPair f x i ∧ M.atPair f y j ∧ M.mem i j
  obtain ⟨r,s,h⟩ := binarySet c (P:=R) (by apply D.binary;unfold R;fo)
  refine ⟨_,s,graph m,fun x hx a => ?_⟩
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := o _ (ht _ (m.2 _ hx).1 _ ha)
    exact ⟨_,hi,(h _ _ hi hx).mpr ⟨_,_,(m.2 _ hi).2,(m.2 _ hx).2,ha⟩,(m.2 _ hi).2⟩
  rintro ⟨_,hi,e,p⟩
  obtain ⟨_,_,l,k,g⟩ := (h _ _ hi hx).mp e
  rw [(val (graph m) l).2,(val (graph m) k).2] at g
  rw [(val (graph m) p).2]
  exact g

theorem archiveReal (h : Baire M x) : ∃ u, Archive M u x := by
  apply archiveExists
  intro i hi
  obtain ⟨_,l,rfl⟩ := h.1 _ hi
  exact (expressOrd (natOrdinal l)).ordered (expressOrd (natOrdinal (h.2 _ l).1))

theorem realCollapseOD (ad : ADPlus M) (hc : Cantor M c) (ht : M.isTrans t)
    (sm : RealImage M c t) (hx : M.mem x t) : ∃ u, Ordinals M u ∧ RelativeOD M u u x := by
  obtain ⟨f,m,o⟩ := sm.total (fun e => z.empty_spec _ (e ▸ hx))
  obtain ⟨r,s,k⟩ := membershipFold ht m o
  obtain ⟨_,ord,g⟩ := describesRelation ad hc s
  obtain ⟨_,hi,rfl⟩ := o _ hx
  obtain ⟨_,a⟩ := archiveReal (cantorBaire hc hi)
  obtain ⟨_,u⟩ := tagExists ord a.1
  exact ⟨_,u.ord,AtRoot.od ⟨_,_,_,_,_,_,ord,u,a,hc,g,k,(m.2 _ hi).2⟩⟩

theorem RealImage.union (sa : RealImage M c a) (sb : RealImage M c b) (hc : Cantor M c) :
    RealImage M c (join M a b) := by
  by_cases e : a = M.empty
  · have eq : join M a b = b := z.ext _ _ fun x =>
      joinH.trans (or_iff_right (fun h => z.empty_spec _ (e ▸ h)))
    exact eq.symm ▸ sb
  by_cases h : b = M.empty
  · have eq : join M a b = a := z.ext _ _ fun x =>
      joinH.trans (or_iff_left (fun k => z.empty_spec _ (h ▸ k)))
    exact eq.symm ▸ sa
  obtain ⟨f,m,o⟩ := sa.total e
  obtain ⟨g,n,p⟩ := sb.total h
  have st := ((omegaSmall M).real hc).sub (twoSub M)
  obtain ⟨t,ht⟩ := productExists M.two c
  have sm := st.product (realSelf c) hc ht
  let R := fun x y => ∃ i j, x = M.ordered i j ∧
    ((i = M.empty ∧ M.atPair f j y) ∨ (i = M.one ∧ M.atPair g j y))
  have d : DefRel M R := by apply D.binary;unfold R;fo
  apply partialRange d sm
  · intro y hy
    rcases joinH.mp hy with l|l
    · obtain ⟨_,hi,rfl⟩ := o _ l
      have q : M.mem M.empty M.two := succMem.mpr (.inl (succMem.mpr (.inr rfl)))
      exact ⟨_,(ht _).mpr ⟨_,_,q,hi,rfl⟩,_,_,rfl,.inl ⟨rfl,(m.2 _ hi).2⟩⟩
    obtain ⟨_,hi,rfl⟩ := p _ l
    have q : M.mem M.one M.two := succMem.mpr (.inr rfl)
    exact ⟨_,(ht _).mpr ⟨_,_,q,hi,rfl⟩,_,_,rfl,.inr ⟨rfl,(n.2 _ hi).2⟩⟩
  rintro _ _ _ _ _ _ ⟨_,_,rfl,l⟩ ⟨_,_,q,k⟩
  obtain ⟨rfl,rfl⟩ := orderedEq.mp q
  rcases l with ⟨rfl,v⟩|⟨rfl,v⟩ <;> rcases k with ⟨e,w⟩|⟨e,w⟩
  · exact (val (graph m) v).2.trans (val (graph m) w).2.symm
  · exact (nonzero _ e.symm).elim
  · exact (nonzero _ e).elim
  exact (val (graph n) v).2.trans (val (graph n) w).2.symm

theorem imageSingleton (hc : Cantor M c) (x : M.obj) : RealImage M c (M.singleton x) := by
  obtain ⟨_,k⟩ := cantorPoint hc
  apply partialRange (R:=fun _ y => y = x) (by apply D.binary;fo) (realSelf c)
  · exact fun _ h => ⟨_,k,single.mp h⟩
  exact fun _ _ _ _ _ _ l r => l.trans r.symm

end IU611.L
