import QuadraticCharacterization1636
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
namespace Labelled
open Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}
variable {R' : Free P}
variable {lie : Bool} {G': Space s}

theorem room (h : V.Next V.omegaTwo T) : ∃ Y, V.sub Y T ∧
    (∀ y, V.mem y Y → ¬V.mem y V.omegaTwo) ∧ V.AtMost V.omegaTwo Y := by
  obtain ⟨Y,t⟩ := V.defineSet T (fun y => ¬V.mem y V.omegaTwo) (by cells1634)
  refine ⟨Y,fun _ m => ((t _).mp m).1,fun _ m => ((t _).mp m).2,?_⟩
  obtain ⟨I,o,e⟩ := V.laws.choice Y
  rcases ord_compare o (inf_two V).1.1 with s|s
  · exact IU16410.ZFCModel.trans (sub_bound s) (sym_bound e)
  have w := IU16410.ZFCModel.trans (IU16410.small_of_equinum e) (sub_bound ((inf_two V).1.1.1 _ s))
  have a : V.sub T (join V V.omegaTwo Y) := by
    intro i m
    rw [join_iff,t]
    exact or_iff_not_imp_left.mpr (fun n => ⟨m,n⟩)
  exact (smaller h.1 h.2.1 (IU16410.ZFCModel.trans (sub_bound a)
    (join_bound (inf_two V) (V.refl_bound _) w))).elim

theorem fill (u : V.AtMost X Y) (a : V.mem o X) :
    ∃ f, V.Map f Y X ∧ ∀ x, V.mem x X → ∃ i, V.mem i Y ∧ V.ev f i = x := by
  obtain ⟨g,m,n⟩ := u
  obtain ⟨f,k,t⟩ := totalize (R:=fun i x => V.ev g x = i) (by cells1634) Y X a
  refine ⟨f,k,fun x b => ⟨_,ev_mem m b,?_⟩⟩
  have w := ev_mem m b
  rw [ev_map k w]
  exact ev_inj m n (k.2 _ w).1 b (t _ w ⟨x,b,rfl⟩)

structure Aligned (P : Space s) (T J f C : V.obj) : Prop extends Basis P T J f where
  low : V.AtMost J V.omegaTwo
  before : ∀ i, V.mem i V.omegaTwo → V.mem (V.ev f i) C
  full : ∀ x, V.mem x C → ∃ i, V.mem i V.omegaTwo ∧ V.ev f i = x
  pivots : ∀ i, V.mem i J ↔ V.mem i T ∧ Pivot P f i

theorem sparse (m : Basis P T J f) (h : V.AtMost P.X V.omegaTwo) : V.AtMost J V.omegaTwo := by
  obtain ⟨g,v,w⟩ := V.func J P.X (V.ev f) (by cells1634) (fun _ k => m.mem k)
  refine IU16410.ZFCModel.trans ⟨g,v,?_⟩ h
  intro i j a b e
  rw [←ev_map v a,←ev_map v b,w _ a,w _ b] at e
  rcases m.ord.2.2 i j (m.sub _ a) (m.sub _ b) with k|k|k
  · exact k
  · obtain ⟨U,_,r,n⟩ := m.independent _ b
    exact (n (e ▸ r _ k)).elim
  obtain ⟨U,_,r,n⟩ := m.independent _ a
  exact (n (e.symm ▸ r _ k)).elim

end Labelled
end Interval
end IU1636.Relative
