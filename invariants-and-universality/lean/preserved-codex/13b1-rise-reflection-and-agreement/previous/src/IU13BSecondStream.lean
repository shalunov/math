import IU13BSecondUnion

namespace IU13B.ModelBT.Wadge.Rank.Successor
open IU16410 IU16410.ZFCModel IU11121.Forcing Line.Lz Line.Dyad
open IU13B2.Dyadic IU13B1.Large
variable {M E : ZFCModel.{0}} {P V T X p q x y i j A B α β : M.obj} {G : Set M.obj}
set_option maxHeartbeats 1600000

variable {r s k l n u v w a b c h H K Z : M.obj}

open IU16410.ZFCModel.Bank13B2 Projective
variable {D : Stock M} {f t J : M.obj} {m : M.Map f (C M) (C M)}
  {e : Inclusion M E} {R Z₁ : E.obj}

theorem push_row (b : Combined e G R) (a : M.ordered s H ∈ G)
    (v : Row M s i k u w) : Row E R (e.j i) (e.j k) (e.j u) (e.j w) :=
  (b _).mpr ⟨_,_,a,(transferRow e _ _ _ _ _).mpr v⟩

theorem union_term (g : Generic (second D f m) G) (b : Combined e G R)
    (a : M.ordered s H ∈ G) (hi : M.mem i M.omega) (hk : M.mem k M.omega)
    (c : Term M M.omega (C M) s i k) :
    Term E E.omega (C E) R (e.j i) (e.j k) := by
  refine ⟨?_,?_,?_⟩
  · intro l _ x _ y _ v
    obtain ⟨_,_,t,q,u,w,hq,hu,hw,z,rfl,rfl,rfl⟩ := at_row g b v
    obtain ⟨d,f',j⟩ := c.1 _ hq _ hu _ hw (stable g a hi hk c t hq hu hw z)
    exact ⟨congrArg e.j d,(transferSub e _ _).mpr f',(transferSub e _ _).mpr j⟩
  · intro u _ sub
    obtain ⟨x,hx,rfl⟩ := binary_preimage e hk sub
    have mx : real M x := (M.laws.power_spec _ _).mpr fun _ m => M.omega_ord.1 _ hk _ (hx _ m)
    obtain ⟨v,hv,w,n⟩ := c.2.1 x mx hx
    refine ⟨_,real_image e hv,push_row b a w,?_⟩
    intro y _ t
    obtain ⟨_,_,j,l,q,z,hl,hq,hz,d,u₁,u₂,rfl⟩ := at_row g b t
    obtain rfl := e.inj _ _ u₁
    obtain rfl := e.inj _ _ u₂
    exact congrArg e.j (n _ hz (stable g a hi hk c j hl hq hz d))
  intro j hj
  obtain ⟨n,hn,rfl⟩ := (e.members _ _).mp hj
  obtain ⟨x,hx,y,hy,u,hu,v,hv,t,z,d,nv⟩ := c.2.2 n hn
  exact ⟨_,real_image e hx,_,real_image e hy,_,real_image e hu,_,real_image e hv,
    push_row b a t,push_row b a z,(transferWord e _ _ _).mpr d,fun h => nv (e.inj _ _ h)⟩

theorem stream (g : Generic (second D f m) G) (b : Combined e G R) : Stream E R := by
  intro i hi
  rw [←e.natural] at hi
  obtain ⟨n,hn,rfl⟩ := (e.members _ _).mp hi
  obtain ⟨_,_,a,_,hk,u⟩ := long g hn
  exact ⟨_,by rw [←e.natural]; exact (e.mem _ _).mpr hk,union_term g b a hn hk u⟩

theorem read_old (g : Generic (second D f m) G) (b : Combined e G R)
    {v : E.obj} (q : Out E E.omega (C E) R (e.j i) (e.j x) v) :
    ∃ s H, M.ordered s H ∈ G ∧ ∃ y, Out M M.omega (C M) s i x y ∧ e.j y = v := by
  obtain ⟨_,_,_,_,_,d,t⟩ := q
  obtain ⟨s,H,p,k,u,w,hk,hu,hw,z,rfl,rfl,rfl⟩ := at_row g b d
  exact ⟨_,_,p,w,⟨hw,k,hk,u,hu,z,(transferWord e _ _ _).mp t⟩,rfl⟩

end IU13B.ModelBT.Wadge.Rank.Successor
