import ConjugationLower1636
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
namespace Conjugation
open Multiplication Language
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

def Record (V : ZFCModel.{0}) (H : V.obj) :=
  Semi V H ∧ H = V.ordered (obj V H) (π₁ V H) ∧
    ∃ o I, V.mem o (obj V H) ∧ V.Map I (obj V H) (obj V H) ∧
      ∀ x, V.mem x (obj V H) →
        mul V H o x = x ∧ mul V H x o = x ∧
        mul V H (V.ev I x) x = o ∧ mul V H x (V.ev I x) = o

theorem recordDP (V : ZFCModel.{0}) : DP (singleC V) (Record V) := by
  unfold Record
  apply DP.both (semiDP V)
  unfold mul obj
  cells1634

theorem record (G : GroupCode V) : Record V (code G) := by
  refine ⟨semi G,?_,?_⟩
  · rw [obj,code,π₀_pair,π₁_pair]
  rw [obj,code,π₀_pair]
  refine ⟨_,G.inv,G.unit_mem,G.unary,?_⟩
  intro x hx
  have h := (G.unary.2 _ hx).1
  have m := (native G).1
  rw [ev_map G.unary hx,←tableDF m G.unit_mem hx,←tableDF m hx G.unit_mem,
    ←tableDF m h hx,←tableDF m hx h]
  exact ⟨(G.unit_law x hx).1,(G.unit_law x hx).2,G.inv_law x hx⟩

theorem extract (h : Record V H) : ∃ G : GroupCode V, H = code G := by
  obtain ⟨s,e,o,I,u,w,k⟩ := h
  have m := from_semi s
  have p (x) (hx : V.mem x (obj V H)) :
      V.productAt (π₁ V H) o x = x ∧ V.productAt (π₁ V H) x o = x ∧
      V.productAt (π₁ V H) (V.app I x) x = o ∧ V.productAt (π₁ V H) x (V.app I x) = o := by
    have t := k x hx
    rw [ev_map w hx] at t
    have j := (w.2 x hx).1
    unfold mul at t
    rw [ev_map s.2.1 (pair_mem u hx),ev_map s.2.1 (pair_mem hx u),ev_map s.2.1 (pair_mem j hx),
      ev_map s.2.1 (pair_mem hx j)] at t
    exact t
  have g : GroupOn V.toSets (obj V H) (π₁ V H) o I :=
    ⟨m.1,w,u,m.2.2,fun x hx => ⟨(p x hx).1,(p x hx).2.1⟩,fun x hx => (p x hx).2.2⟩
  exact ⟨group g,e⟩

end Conjugation
end Interval
end IU1636.Relative
