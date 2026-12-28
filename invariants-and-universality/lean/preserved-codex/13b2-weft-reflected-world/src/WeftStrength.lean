import WeftEmbedding
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open IU13B1.Large
variable {δ α κ η ρ : V.obj}

theorem iso_strength (e : Inclusion V E) (t : Function.Surjective e.j)
    (a : V.mem l δ) (u : Strength V δ A κ l) :
    Strength E (e.j δ) (e.j A) (e.j κ) (e.j l) := by
  intro θ o x
  obtain ⟨r,b,_⟩ := iso_inverse e t
  obtain ⟨θ,rfl⟩ := t θ
  have o₀ : V.Ordinal θ := by simpa only [b] using ordinal_up r o
  have h := (e.mem _ _).mp x
  obtain ⟨H,N,j,s,y,p,q,m,z,d,f,g⟩ := u θ o₀ h
  obtain ⟨_,w⟩ := s.1
  have th := lift_app e w (end_mem V θ)
  have la := lift_app e w ((V.mem_succ _ _).mpr (.inl (o₀.1 _ h _ a)))
  have hlevels : V.sub κ (V.app H θ) := by
    intro x y
    apply (s.2 θ (end_mem V θ) x).mpr
    obtain ⟨u,w₀,w₁⟩ := (s.2 θ (end_mem V θ) κ).mp m
    have step := w₁ x y
    have p₀ := (s.2 u ((V.mem_succ _ _).mpr (.inl w₀)) x).mp step
    obtain ⟨v,u₀,u₁⟩ := p₀
    exact ⟨v,o₀.1 _ w₀ _ u₀,u₁⟩
  refine ⟨_,_,e.j j,iso_levels e t o₀ s,Rise.trans_image e y,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [th]
    exact iso_elementary e t p
  · rwa [th,e.mem]
  · rwa [th,e.mem]
  · intro i i₀
    obtain ⟨i,v,rfl⟩ := (e.members _ _).mp i₀
    rw [lift_app e p.1 (hlevels _ v),z _ v]
  · rwa [lift_app e p.1 m,e.mem]
  · rwa [la,transferSub]
  intro x x₀
  rw [la] at x₀
  obtain ⟨x,j₀,rfl⟩ := (e.members _ _).mp x₀
  rw [lift_app e p.1 q,e.mem,e.mem]
  exact g _ j₀

theorem iso_woodin (e : Inclusion V E) (t : Function.Surjective e.j) (u : Woodin V δ) :
    Woodin E (e.j δ) := by
  obtain ⟨h,H,c,k⟩ := u
  refine ⟨iso_inaccessible e t h,_,iso_levels e t h.1.1 c,?_⟩
  intro A i
  obtain ⟨A,rfl⟩ := t A
  obtain ⟨_,m⟩ := c.1
  rw [lift_app e m (end_mem V δ),transferSub] at i
  obtain ⟨κ,l,d,o,p⟩ := k A i
  refine ⟨_,(e.mem _ _).mpr l,iso_card e t d,?_,?_⟩
  · rwa [←e.natural,e.mem]
  intro a b f
  obtain ⟨a,a₀,rfl⟩ := (e.members _ _).mp f
  exact iso_strength e t a₀ (p _ ((e.mem _ _).mp b) a₀)

end IU13B2.Dyadic.InternalTree.Loom
