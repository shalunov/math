import InterpolationAxes1636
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
namespace Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}

structure Frame (P Q : Space s) (r t : V.obj) : Prop where
  forward : V.Map r P.X Q.X
  backward : V.Map t Q.X P.X
  go : Linear P Q (V.ev r)
  back : Linear Q P (V.ev t)
  recover : ∀ ⦃x⦄, V.mem x P.X → V.ev t (V.ev r x) = x

theorem Frame.inj (h : Frame P Q r t) : V.InjOn r P.X := by
  intro x y a b e
  rw [←ev_map h.forward a,←ev_map h.forward b] at e
  exact (h.recover a).symm.trans ((congrArg (V.ev t) e).trans (h.recover b))

theorem Basis.relabel (a : Basis P I J f) (b : Basis Q K L g) (u : V.Map l J L)
    (k : V.InjOn l J) : ∃ r t, Frame P Q r t ∧ ∀ j, V.mem j J →
      V.ev r (V.ev f j) = V.ev g (V.ev l j) := by
  obtain ⟨r,m,d,y⟩ := a.prescribe (Q:=Q) (α:=fun j => V.ev g (V.ev l j))
    (fun z => (DF.const _ _).ev ((DF.const _ _).ev z)) (fun _ h => b.mem (ev_mem u h))
  obtain ⟨p,q,w⟩ := totalize (R:=fun i x => ∃ j, V.mem j J ∧ V.ev l j = i ∧ V.ev f j = x)
    (by cells1634) L P.X P.zero
  obtain ⟨t,n,e,v⟩ := b.interpolate (Q:=P) q
  refine ⟨r,t,⟨m,n,d,e,a.ext (e.compose d) (Linear.id P) ?_⟩,y⟩
  intro j h
  have x := ev_mem u h
  change V.ev t (V.ev r (V.ev f j)) = V.ev f j
  rw [y _ h,v _ x,ev_map q x]
  obtain ⟨i,hi,s,c⟩ := w _ x ⟨_,a.mem h,j,h,rfl,rfl⟩
  obtain rfl := ev_inj u k hi h s
  exact c.symm

theorem Axes.contain (a : Axes Q V.omegaTwo g) (P : Space s)
    (u : V.AtMost P.X V.omegaTwo) : ∃ r t, Frame P Q r t := by
  obtain ⟨I,J,f,b,w⟩ := basis P
  obtain ⟨l,m,k⟩ := IU16410.ZFCModel.trans (sub_bound b.sub) (IU16410.ZFCModel.trans w u)
  obtain ⟨r,t,h,_⟩ := b.relabel a.toBasis m k
  exact ⟨r,t,h⟩

theorem Frame.operate {δ : V.obj → V.obj → V.obj} (h : Frame P Q r t)
    (a : Basis P I J f) (c : Bilinear P P P γ) (d : Bilinear Q Q Q δ)
    (k : ∀ i j, V.mem i J → V.mem j J → V.ev r (γ (V.ev f i) (V.ev f j)) =
      δ (V.ev r (V.ev f i)) (V.ev r (V.ev f j))) :
    ∀ ⦃x y⦄, V.mem x P.X → V.mem y P.X → V.ev r (γ x y) = δ (V.ev r x) (V.ev r y) := by
  have u : Bilinear P P Q (fun x y => V.ev r (γ x y)) :=
    ⟨fun x y => h.go.df (c.df x y),fun _ w => h.go.compose (c.left w),
      fun _ w => h.go.compose (c.right w)⟩
  have v : Bilinear P P Q (fun x y => δ (V.ev r x) (V.ev r y)) :=
    ⟨fun x y => d.df (h.go.df x) (h.go.df y),fun _ w => (d.left (h.go.into w)).compose h.go,
      fun _ w => (d.right (h.go.into w)).compose h.go⟩
  exact a.ext₂ a u v k

end Interpolation
end Interval
end IU1636.Relative
