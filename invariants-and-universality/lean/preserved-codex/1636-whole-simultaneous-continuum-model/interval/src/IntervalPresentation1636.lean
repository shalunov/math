import IntervalReduction1636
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

namespace Multiplication
variable {μ ν : V.obj → V.obj → V.obj}

structure Labels (V : ZFCModel.{0}) (X Y I J : V.obj) : Prop where
  map : V.Map I X Y
  inj : V.InjOn I X
  onto : ∀ y, V.mem y Y → ∃ x, V.mem x X ∧ V.ev I x = y
  undo : ∀ x, V.mem x X → V.ev J (V.ev I x) = x

theorem labels (b : V.AtMost X V.omegaTwo) :
    ∃ Y I J, V.sub Y V.omegaTwo ∧ Labels V X Y I J := by
  obtain ⟨I,J,m,e⟩ := Palette.inverse b
  obtain ⟨Y,y⟩ := V.defineSet V.omegaTwo (fun j => ∃ x, V.mem x X ∧ V.ev I x = j)
    (by cells1634)
  refine ⟨Y,I,J,fun j h => ((y j).mp h).1,⟨m.1,?_⟩,?_,fun j h => ((y j).mp h).2,e⟩
  · intro x hx
    exact ⟨(y _).mpr ⟨(m.2 _ hx).1,x,hx,ev_map m hx⟩,(m.2 _ hx).2⟩
  intro x z hx hz r
  rw [←ev_map m hx,←ev_map m hz] at r
  exact (e _ hx).symm.trans ((congrArg (V.ev J) r).trans (e _ hz))

theorem transport (d : Binary V μ) (c : OnSet V X μ)
    (l : Labels V X Y I J) :
    ∃ m, V.Map m (sq V Y) Y ∧ Embeds V X μ (V.ordered Y m) I := by
  let val := fun t => V.ev I (μ (V.ev J (π₀ V t)) (V.ev J (π₁ V t)))
  have dv : DF (singleC V) val :=
    (DF.const _ I).ev (d ((DF.const _ J).ev (fieldDF _ false (DF.input V)))
      ((DF.const _ J).ev (fieldDF _ true (DF.input V))))
  have inv (x) (h : V.mem x Y) : V.mem (V.ev J x) X := by
    obtain ⟨a,t,rfl⟩ := l.onto _ h
    rw [l.undo _ t]
    exact t
  obtain ⟨m,b,r⟩ := V.func (sq V Y) Y val dv
    (fun _ h => ev_mem l.map (c (inv _ (first h)) (inv _ (second h))))
  refine ⟨m,b,⟨by simpa only [obj,π₀_pair] using l.map,l.inj,?_⟩⟩
  intro x y hx hy
  rw [mul,π₁_pair,r _ (pair_mem (ev_mem l.map hx) (ev_mem l.map hy))]
  unfold val
  rw [π₀_pair,π₁_pair,l.undo _ hx,l.undo _ hy]

theorem presentation (d : Binary V μ) (c : OnSet V X μ) (a : Assoc V X μ)
    (b : V.AtMost X V.omegaTwo) (x : V.mem o X) :
    ∃ H, Semi V H ∧ V.sub (obj V H) V.omegaTwo ∧ H = V.ordered (obj V H) (π₁ V H) ∧
      ∃ f, Embeds V X μ H f := by
  obtain ⟨Y,I,J,y,l⟩ := labels b
  obtain ⟨m,v,r⟩ := transport d c l
  have e : obj V (V.ordered Y m) = Y := π₀_pair _ _ _
  refine ⟨_,⟨⟨_,ev_mem r.map x⟩,by rw [e,π₁_pair]; exact v,?_⟩,by rw [e];exact y,
    by rw [e,π₁_pair],I,r⟩
  intro i j k h g t
  rw [e] at h g t
  obtain ⟨u,hu,rfl⟩ := l.onto i h
  obtain ⟨v,hv,rfl⟩ := l.onto j g
  obtain ⟨w,hw,rfl⟩ := l.onto k t
  rw [←r.hom hu hv,←r.hom hv hw,←r.hom (c hu hv) hw,←r.hom hu (c hv hw),a hu hv hw]

end Multiplication
end Interval
end IU1636.Relative
