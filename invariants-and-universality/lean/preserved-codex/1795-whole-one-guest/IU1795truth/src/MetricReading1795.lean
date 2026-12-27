import GroupReading1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O : S.{u}}

variable {s : Scene M B} {a b c i j k z f X e m r o D Z K T : S.{u}}
  {d g : Weight.Raw.{u}}
set_option maxHeartbeats 1600000

theorem readCut : Here.cut s a ↔ Cut s.N a := by
  exact ⟨fun ⟨x,⟨i,j,_⟩,y,z⟩ => ⟨x,⟨i,j⟩,y,z⟩,fun h =>
    ⟨h.shape,⟨_,h.finite.choose_spec,trivial⟩,h.upper,h.rounded⟩⟩

theorem readMetric (h : d.Sound s.V) (hd : D ∈ s.V) (hz : Z ∈ s.V) :
    Here.compatible s d.X d.opens D Z ↔ Compatible s.V s.N (d.indexed d.X d.X) D Z := by
  constructor
  · rintro ⟨⟨fn,cuts,zero,sym,tri⟩,balls,base⟩
    refine ⟨hd,hz,(readBinary h.carrier).mp fn,?_,zero,?_,?_,?_,base⟩
    · intro x y b t
      obtain ⟨i,j,k⟩ := s.triple hd t
      exact readCut.mp (cuts _ i _ j _ k t)
    · intro x y b t
      obtain ⟨i,j,k⟩ := s.triple hd t
      exact sym _ i _ j _ k t
    · intro x y z n k l j p q v w
      obtain ⟨i,r,_⟩ := s.triple hd v.choose_spec.2.1
      obtain ⟨_,u,_⟩ := s.triple hd w.choose_spec.2.1
      exact tri _ i _ r _ u n k l j p q v w
    intro x hx n k hn
    obtain ⟨u,hu,eq⟩ := balls x hx n k hn
    exact ⟨_,hu,fun _ => ⟨fun t => (eq _ (s.down (s.down h.topology hu) t)).mp t,
      fun t => (eq _ (s.down h.carrier t.1)).mpr t⟩⟩
  intro u
  refine ⟨⟨(readBinary h.carrier).mpr u.fn,fun _ _ _ _ _ _ t => readCut.mpr (u.cuts _ _ _ t),
    u.zero,fun _ _ _ _ _ _ => u.symm _ _ _,fun _ _ _ _ _ _ => u.triangle _ _ _⟩,?_,u.localBase⟩
  intro x hx n k hn
  obtain ⟨_,a,t⟩ := u.balls x hx n k hn
  exact ⟨_,a,fun _ _ => t _⟩

theorem readInvariant (h : d.Sound s.V) :
    Here.invariant s d.X d.e d.mul d.inv d.opens ↔ (d.indexed d.X d.X).SIN s.V := by
  constructor
  · intro f u hu he
    obtain ⟨a,ha,t,z,v⟩ := f _ hu he
    refine ⟨a,ha,t,z,fun _ i _ j _ r _ _ x y =>
      v _ i _ j _ (s.edge h.inverse r).2 r _ (s.edge h.product x).2 _
        (s.edge h.product y).2 x y⟩
  intro f u hu he
  obtain ⟨a,ha,t,z,v⟩ := f _ hu he
  exact ⟨a,ha,t,z,fun _ i _ j _ _ r _ _ _ _ => v _ i _ j _ r _ _⟩

theorem readOption (h : d.Sound s.V) :
    Here.optionHost s d.X d.e d.mul d.inv d.opens d.mode ↔ d.Alternative s.V s.N := by
  constructor
  · rintro (⟨_,hd,_,hz,q,a⟩|⟨q,a⟩)
    · exact Or.inl ⟨_,_,q,(readMetric h hd hz).mp a⟩
    exact Or.inr ⟨q,(readInvariant h).mp a⟩
  rintro (⟨_,_,q,a⟩|⟨q,a⟩)
  · exact Or.inl ⟨_,a.distance,_,a.values,q,(readMetric h a.distance a.values).mpr a⟩
  exact Or.inr ⟨q,(readInvariant h).mpr a⟩

theorem readRow (hX : d.X ∈ s.V) (hm : d.mul ∈ s.V) (hr : d.inv ∈ s.V)
    (ho : d.opens ∈ s.V) (ha : d.mode ∈ s.V) :
    Here.row s z d.X d.e d.mul d.inv d.opens d.mode ↔
      z.Equiv d.code ∧ d.Sound s.V ∧ d.Alternative s.V s.N := by
  refine ⟨fun ⟨q,h,t⟩ => ?_,fun ⟨q,h,t⟩ => ⟨q,groupOfSound h,(readOption h).mpr t⟩⟩
  have v := soundOfGroup hX hm hr ho ha h
  exact ⟨q,v,(readOption v).mp t⟩

theorem readFamily (ht : T ∈ s.V) :
    Here.family s T K ↔ Weight.Family s.V s.N K T := by
  constructor
  · intro h
    refine ⟨ht,fun _ i => ?_⟩
    obtain ⟨A,hA,v,_,b,hb,q,hq,w,hw,y,hy,r,p⟩ := h _ i
    obtain ⟨l,t,f⟩ := (readRow (d := ⟨A,v,b,q,w,y⟩) hA hb hq hw hy).mp r
    exact ⟨_,l,t,f,p⟩
  intro h _ i
  obtain ⟨d,v,u,r,p⟩ := h.members _ i
  exact ⟨_,u.carrier,_,s.down u.carrier u.unit,_,u.product,_,u.inverse,_,u.topology,_,u.modeIn,
    ⟨v,groupOfSound u,(readOption u).mpr r⟩,p⟩

end IU1795.Forcing
end
