import IntervalReads1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}

namespace Equations
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v P' : V.obj}

theorem project_map (ht : V.mem t I) (m : ∀ x, V.mem x Y → V.Map x I X) (a : V.Map v n Y) :
    ∃ w, V.Map w n X ∧ ∀ i, V.mem i n → V.ev w i = V.ev (V.ev v i) t :=
  V.func n X _ (by cells1634) (fun _ h => ev_mem (m _ (ev_mem a h)) ht)

theorem project (ht : V.mem t I) (m : ∀ x, V.mem x Y → V.Map x I X)
    (z : V.ev d t = o)
    (b : ∀ k, V.mem k K → ∀ x y, V.mem x Y → V.mem y Y →
      V.ev (ν k x y) t = μ k (V.ev x t) (V.ev y t))
    (hn : V.mem n V.omega) (a : V.Map v V.omega Y) (h : Reads V K Y d ν v r n p) :
    ∃ w f, V.Map w V.omega X ∧ Reads V K X o μ w f n p ∧
      ∀ i, V.mem i n → V.ev f i = V.ev (V.ev r i) t := by
  obtain ⟨w,c,u⟩ := project_map ht m a
  obtain ⟨f,g,l⟩ := project_map ht m h.1
  refine ⟨w,f,c,⟨g,?_⟩,l⟩
  intro i hi
  rw [l _ hi]
  rcases h.2 i hi with ⟨s,e⟩|⟨j,y,s,e⟩|⟨k,x,y,q,j,r',s,e⟩
  · exact .inl ⟨s,by rw [e,z]⟩
  · exact .inr (.inl ⟨j,y,s,by rw [e,u _ y]⟩)
  have x' := (V.omega_ord.2.1 _ hn _ hi _ j)
  have y' := (V.omega_ord.2.1 _ hn _ hi _ r')
  exact .inr (.inr ⟨k,x,y,q,j,r',s,by rw [e,l _ x',l _ y',b k q _ _ (ev_mem h.1 x') (ev_mem h.1 y')]⟩)

theorem subpower (m : ∀ x, V.mem x Y → V.Map x I X)
    (z : ∀ t, V.mem t I → V.ev d t = o)
    (b : ∀ k, V.mem k K → ∀ x y, V.mem x Y → V.mem y Y → ∀ t, V.mem t I →
      V.ev (ν k x y) t = μ k (V.ev x t) (V.ev y t))
    (s : Satisfies V K E X o μ) : Satisfies V K E Y d ν := by
  intro n p i j e q u v w f a h
  apply ev_ext (m _ (ev_mem h.1 u)) (m _ (ev_mem h.1 v))
  intro t ht
  obtain ⟨_,_,c,l,r⟩ := project ht m (z t ht)
    (fun k hk x y hx hy => b k hk x y hx hy t ht) q.1 a h
  exact (r _ u).symm.trans ((s _ _ _ _ e q u v _ _ c l).trans (r _ v))

end Equations
end Interval
end IU1636.Relative
