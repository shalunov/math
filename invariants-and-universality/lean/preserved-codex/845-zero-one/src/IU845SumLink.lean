import IU845RealLink
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}

theorem fromSum (ha : Good β A) (hb : Good β B) (hc : Good β X)
    (e : IU844.RSum β.w A B X) : CutSum β.w A B X := by
  by_cases na : EmptySet A
  · apply Or.inl
    refine ⟨na,β.Z.ext _ _ (fun i => ⟨fun ib => (e i).mpr (.inr (.inl ib)),?_⟩)⟩
    intro ix
    rcases (e i).mp ix with ia|ib|⟨a,_,_,aa,_⟩
    · exact (na _ ia).elim
    · exact ib
    · exact (na a aa).elim
  by_cases nb : EmptySet B
  · apply Or.inr
    apply Or.inl
    refine ⟨nb,β.Z.ext _ _ (fun i => ⟨fun ia => (e i).mpr (.inl ia),?_⟩)⟩
    intro ix
    rcases (e i).mp ix with ia|ib|⟨_,b,_,_,bb,_⟩
    · exact ia
    · exact (nb _ ib).elim
    · exact (nb b bb).elim
  apply SumAt.cut _ ha hb hc na nb
  intro v
  constructor
  · rintro ⟨p,px,cp⟩
    rcases (e p).mp px with pa|pb|⟨a,b,t,aa,bb,sm,fl⟩
    · obtain ⟨y,yb,yp⟩ := hb.some nb
      exact ⟨v,y,⟨p,pa,cp⟩,yb,lt_add_of_pos_right _ yp⟩
    · obtain ⟨x,xa,xp⟩ := ha.some na
      exact ⟨x,v,xa,⟨p,pb,cp⟩,lt_add_of_pos_left _ xp⟩
    · obtain ⟨x,ca⟩ := codeFrac β (ha.1 _ aa)
      obtain ⟨y,cb⟩ := codeFrac β (hb.1 _ bb)
      exact ⟨x,y,⟨a,aa,ca⟩,⟨b,bb,cb⟩,(lt cp (ofSum ca cb sm)).mp fl⟩
  · rintro ⟨x,y,⟨a,aa,ca⟩,⟨b,bb,cb⟩,vxy⟩
    obtain ⟨t,sm,ct⟩ := sumCode ca cb
    obtain ⟨p,cp⟩ := codeEx v
    exact ⟨p,(e p).mpr (.inr (.inr ⟨a,b,t,aa,bb,sm,(lt cp ct).mpr vxy⟩)),cp⟩

theorem toSum (ha : Good β A) (hb : Good β B) (hc : Good β X)
    (s : CutSum β.w A B X) : IU844.RSum β.w A B X := by
  intro p
  constructor
  · intro px
    by_cases na : EmptySet A
    · rcases s with ⟨_,rfl⟩|⟨_,rfl⟩|⟨ne,_⟩
      · exact .inr (.inl px)
      · exact .inl px
      · exact (ne na).elim
    by_cases nb : EmptySet B
    · rcases s with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,ne,_⟩
      · exact .inr (.inl px)
      · exact .inl px
      · exact (ne nb).elim
    obtain ⟨v,cp⟩ := codeFrac β (hc.1 _ px)
    obtain ⟨x,y,⟨a,aa,ca⟩,⟨b,bb,cb⟩,vxy⟩ := (s.sumAt ha hb na nb v).mp ⟨p,px,cp⟩
    obtain ⟨t,sm,ct⟩ := sumCode ca cb
    exact .inr (.inr ⟨a,b,t,aa,bb,sm,(lt cp ct).mpr vxy⟩)
  · rintro (pa|pb|⟨a,b,t,aa,bb,sm,fl⟩)
    · exact s.subs.1 _ pa
    · exact s.subs.2 _ pb
    · obtain ⟨x,ca⟩ := codeFrac β (ha.1 _ aa)
      obtain ⟨y,cb⟩ := codeFrac β (hb.1 _ bb)
      have rp : IU844.Rational β.w p := by
        obtain ⟨i,j,_,_,_,_,rp,_⟩ := fl
        exact ⟨i,j,rp⟩
      obtain ⟨v,cp⟩ := coded β rp
      exact (hc.iff cp).mpr ((s.sumAt ha hb (fun e => e a aa) (fun e => e b bb) v).mpr
        ⟨x,y,⟨a,aa,ca⟩,⟨b,bb,cb⟩,(lt cp (ofSum ca cb sm)).mp fl⟩)

end IU845.Join
