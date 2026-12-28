import IntervalTables1636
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

namespace Language
open Multiplication
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

variable {op : V.obj → V.obj → V.obj}

theorem from_semi (h : Semi V H) : Semigroup V.toSets (obj V H) (π₁ V H) := by
  have d : Represents V (obj V H) (π₁ V H) (mul V H) :=
    ⟨table_map.mpr h.2.1,fun _ _ a b => (ev_map h.2.1 (pair_mem a b)).symm⟩
  exact (d.semi h.1).mpr h.2.2

theorem to_semi (h : Semigroup V.toSets X M) : Semi V (V.ordered X M) := by
  unfold Semi
  rw [obj,π₀_pair,π₁_pair]
  exact ⟨h.2.1,table_map.mp h.1,((native h.1).semi h.2.1).mp h⟩

theorem ambient (h : Family V.toSets U) : Ambient V U := by
  intro H p
  obtain ⟨X,M,rfl,a,b⟩ := h H p
  exact ⟨to_semi a,by rw [obj,π₀_pair]; exact b⟩

theorem Represents.hom (h : Represents V X M op) (a : Semi V H) :
    Hom V.toSets X M (obj V H) (π₁ V H) ↔ ∃ f, Embeds V X op H f := by
  constructor
  · rintro ⟨f,m,j,d⟩
    refine ⟨f,m,j,?_⟩
    intro x y u v
    rw [mul,ev_map m (h.closed u v),ev_map m u,ev_map m v,
      ev_map a.2.1 (pair_mem (m.2 _ u).1 (m.2 _ v).1),←h.same u v]
    exact d x y u v
  rintro ⟨f,b⟩
  refine ⟨f,b.map,b.inj,?_⟩
  intro x y u v
  have w := b.hom u v
  rw [mul,ev_map b.map (h.closed u v),ev_map b.map u,ev_map b.map v,
    ev_map a.2.1 (pair_mem (b.map.2 _ u).1 (b.map.2 _ v).1),←h.same u v] at w
  exact w

theorem capture (r : Universal V.toSets E U) (d : Binary V op) (c : OnSet V X op)
    (a : Assoc V X op) (z : Zero V X op o) (b : V.AtMost X V.omegaTwo)
    (e : Equations.Satisfies V V.one E X o (fun _ => op)) :
    ∃ H, V.mem H U ∧ ∃ f, Embeds V X op H f := by
  obtain ⟨M,m⟩ := tabulate d c
  obtain ⟨Y,N,y,f⟩ := r.2 X M o (m.model.mpr ⟨a,z,e⟩) b
  refine ⟨_,y,(m.hom (ambient r.1 _ y).1).mp ?_⟩
  rw [obj,π₀_pair,π₁_pair]
  exact f

theorem upper (u : ScaleAt V T) (E : V.obj) : ∃ U, Universal V.toSets E U ∧ V.AtMost U T := by
  obtain ⟨S,s,b,r⟩ := count_all u
  have d : InternalFn V (fun H => V.ordered (obj V H) (π₁ V H)) := by
    intro _ _ _ t
    exact (fieldDF V false t).ordered (fieldDF V true t)
  obtain ⟨U,h,q⟩ := image_family (φ:=fun H => V.ordered (obj V H) (π₁ V H)) d S
  refine ⟨U,⟨?_,?_⟩,IU16410.ZFCModel.trans q b⟩
  · intro H t
    obtain ⟨L,k,rfl⟩ := (h H).mp t
    exact ⟨_,_,rfl,from_semi (s _ k).1,(s _ k).2⟩
  intro X M o g j
  have y := native g.1.1
  obtain ⟨H,m,f⟩ := r X _ (mulDF V (V.ordered X M)) y.closed (y.model.mp g).1 j g.1.2.1
  exact ⟨_,_,(h _).mpr ⟨H,m,rfl⟩,(y.hom (s _ m).1).mpr f⟩

end Language
end Interval
end IU1636.Relative
