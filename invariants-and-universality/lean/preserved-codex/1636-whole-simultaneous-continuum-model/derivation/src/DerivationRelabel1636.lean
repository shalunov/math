import DerivationStore1636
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
namespace Derivation
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

variable {R' : Ring V}

theorem Scaled.relabel (s : Scaled R' K A B e L E μ) (b : V.AtMost R'.space V.omegaTwo) :
    ∃ Y Q d N, V.mem (datum V Y Q d N) (room V) ∧ Record V (datum V Y Q d N) ∧
      Embedding V.toSets R'.space R'.G.mul R'.M Y Q N := by
  obtain ⟨Y,I,J,y,l⟩ := labels b
  let ν := fun k x t => V.ev I (μ k (V.ev J x) (V.ev J t))
  have n : Equations.Ternary V ν := by
    intro _ _ _ _ _ a b c
    exact (DF.const _ I).ev (s.df a ((DF.const _ J).ev b) ((DF.const _ J).ev c))
  have j (x) (a : V.mem x Y) : V.mem (V.ev J x) R'.space := by
    obtain ⟨w,r,rfl⟩ := l.onto _ a
    rw [l.undo _ r]
    exact r
  have c : Equations.Closed V L Y ν :=
    fun _ u _ _ a b => ev_mem l.map (s.closed _ u (j _ a) (j _ b))
  have r : ReflectsOps V K L R'.space R'.G.id Y (V.ev I R'.G.id) V.one μ ν
      (fun _ x => V.ev J x) := by
    refine ⟨s.alphabet,c,ev_mem l.map R'.G.unit_mem,fun _ _ _ a => j _ a,
      fun _ _ => l.undo _ R'.G.unit_mem,?_,?_⟩
    · intro _ _ _ _ _ u a b
      exact l.undo _ (s.closed _ u (j _ a) (j _ b))
    intro x t a b p
    obtain ⟨w,h,rfl⟩ := l.onto _ a
    obtain ⟨z,k,rfl⟩ := l.onto _ b
    have e := p _ ((V.mem_succ _ _).mpr (.inr rfl))
    rw [l.undo _ h,l.undo _ k] at e
    exact congrArg (V.ev I) e
  obtain ⟨P,O,M,t,p,m,_⟩ := (s.view n r).present
  refine ⟨_,_,_,_,store t y,record t,I,l.map,l.inj,?_⟩
  intro x z a b
  have h := (s.agr _ _ a b)
  rw [←ev_map l.map a,←ev_map l.map b,p.same (ev_mem l.map a) (ev_mem l.map b),
      m.same (ev_mem l.map a) (ev_mem l.map b)]
  unfold ν
  rw [l.undo _ a,l.undo _ b,h.1,h.2.1,
    ev_map l.map (field_closed R'.table a b),
    ev_map l.map (Point.pm (⟨x,a⟩ : Point R'.G) ⟨z,b⟩)]
  exact ⟨rfl,rfl⟩

end Derivation
end Interval
end IU1636.Relative
