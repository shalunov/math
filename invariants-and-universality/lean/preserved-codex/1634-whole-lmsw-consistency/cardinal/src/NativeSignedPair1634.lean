import NativeSigned1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

open IU16410.Construct (join join_iff)
noncomputable section
variable {V : ZFCModel.{0}} {P Q : Poset V} {X Y k : V.obj}

theorem signed_pair (ik : V.InfiniteCard k) (a : SignedOrder P k) (b : SignedOrder Q k) :
    SignedOrder (pairOrder V P Q) k := by
  obtain ⟨X,L,N,s⟩ := a
  obtain ⟨Y,J,M,t⟩ := b
  obtain ⟨Z,z⟩ := V.cartesian V.two (join V X Y)
  refine ⟨Z,bothSigns V L J,bothSigns V N M,bothDP s.pos t.pos,bothDP s.neg t.neg,?_,?_,?_⟩
  · rintro _ ⟨p,q,hp,hq,rfl⟩
    exact ⟨both_narrow ik (s.small _ hp).1 (t.small _ hq).1,
           both_narrow ik (s.small _ hp).2 (t.small _ hq).2⟩
  · rintro _ ⟨p,q,hp,hq,rfl⟩ x u v
    simp only [bothSigns,π₀_pair,π₁_pair] at u v
    rcases u with ⟨l,u⟩|⟨l,u⟩ <;> rcases v with ⟨r,v⟩|⟨r,v⟩
    · exact s.separate _ hp _ u v
    · exact (two_tags V).2.2 (ordered_inj (M:=V) (l.symm.trans r)).1
    · exact (two_tags V).2.2 (ordered_inj (M:=V) (r.symm.trans l)).1
    · exact t.separate _ hq _ u v
  · rintro _ _ ⟨p,q,hp,hq,rfl⟩ ⟨r,v,hr,hv,rfl⟩ bad
    simp only [bothSigns,π₀_pair,π₁_pair]
    by_cases c : Compatible P p r
    · have f : ¬ Compatible Q q v := by
        rintro ⟨y,l,m⟩
        obtain ⟨x,i,j⟩ := c
        exact bad ⟨V.ordered x y,pair_refines.mpr ⟨i,l⟩,pair_refines.mpr ⟨j,m⟩⟩
      obtain ⟨x,hx,i,j⟩ := t.oppose _ _ hq hv f
      refine ⟨_,(z _).mpr ⟨_,_,(two_tags V).2.1,(join_iff _ _ _ _).mpr (.inr hx),rfl⟩,?_,?_⟩
      · rw [π₁_pair]; exact .inr ⟨rfl,i⟩
      · rw [π₁_pair]; exact .inr ⟨rfl,j⟩
    obtain ⟨x,hx,i,j⟩ := s.oppose _ _ hp hr c
    refine ⟨_,(z _).mpr ⟨_,_,(two_tags V).1,(join_iff _ _ _ _).mpr (.inl hx),rfl⟩,?_,?_⟩
    · rw [π₁_pair]; exact .inl ⟨rfl,i⟩
    · rw [π₁_pair]; exact .inl ⟨rfl,j⟩

end
end IU1634.Native
