import TreePanel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}

theorem from_panel (h : V.mem s W.stems) (o : Stem V V.omega (C V) s)
    (b : Panel V a B₀ s m u v) (p : Projects V m u v J L) :
    Fragment.Defeat V V.omega (C V) W.Q a B₀ s J L := by
  obtain ⟨n,g,k,inj,ag,w⟩ := b
  have sub : V.sub J (C V) := by
    intro x e
    obtain ⟨_,_,r⟩ := (p.1 _).mp e
    exact (pair_domain g r).2
  have val (x y) (e : V.atPair L x y) : V.mem x J ∧ V.mem y (C V) := by
    obtain ⟨i,t,d,r⟩ := (p.2.2 _ _).mp e
    exact ⟨(p.1 _).mpr ⟨_,t,d⟩,(pair_domain k r).2⟩
  have r : V.Rel J (C V) L (V.atPair L) := by
    refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
    intro z m
    obtain ⟨x,y,rfl⟩ := p.2.1 z m
    exact ⟨x,y,(val _ _ m).1,(val _ _ m).2,rfl⟩
  have l := (r.map (by
    intro x t
    obtain ⟨i,b,d⟩ := (p.1 x).mp t
    refine ⟨_,(k.2 i b).1,(p.2.2 _ _).mpr ⟨_,b,d,(k.2 i b).2⟩,?_⟩
    intro z _ e
    obtain ⟨j,f,h,w⟩ := (p.2.2 _ _).mp e
    obtain rfl := inj i j x b f d h
    exact (map_at k w).symm)).1
  have g' : V.Map u m J :=
    ⟨g.1,fun _ z => ⟨(p.1 _).mpr ⟨_,z,(g.2 _ z).2⟩,(g.2 _ z).2⟩⟩
  have onto : V.Onto u m J := by
    intro x hx
    obtain ⟨i,y,t⟩ := (p.1 _).mp hx
    exact ⟨i,y,map_at g t⟩
  have j := (W.handsets _).mpr ⟨sub,finite_of_le (Fragment.size_of_range g' onto) n⟩
  refine ⟨⟨_,(stock_pair W _ _).mpr ⟨h,j,o⟩,rfl⟩,l,?_,?_⟩
  · intro x e y d
    obtain ⟨i,c,p'⟩ := (p.1 _).mp e
    exact (p.2.2 _ _).mpr ⟨_,c,p',ag i x y c p' d⟩
  rintro t K _ e rfl (z|z)
  · exact (w _ _ _ e rfl).1 z
  obtain ⟨i,x,y,c,d,f,nt⟩ := (w _ _ _ e rfl).2 z.1
  obtain ⟨y',_,p',t⟩ := z.2.2 x ((p.1 _).mpr ⟨_,c,d⟩)
  have eq := (map_at l p').symm.trans (map_at l ((p.2.2 _ _).mpr ⟨_,c,d,f⟩))
  exact nt (eq ▸ t)

theorem panels (W : Stock V) :
    Cross.Failure W a B₀ ↔ ∃ s m u v, V.mem s W.stems ∧ Stem V V.omega (C V) s ∧
      Panel V a B₀ s m u v := by
  rw [Fragment.failure W]
  constructor
  · rintro ⟨s,J,L,e⟩
    obtain ⟨r,k,_,_,_,h⟩ := to_panel (W := W) e
    exact ⟨_,_,_,_,r,k,h⟩
  rintro ⟨s,m,u,v,r,k,h⟩
  obtain ⟨_,_,p⟩ := project h.2.1 h.2.2.1
  exact ⟨_,_,_,from_panel (W := W) r k h p⟩

end IU13B2.Dyadic.InternalTree
