import IntervalLanguageCode1636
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

theorem valid : Valid V.toSets K n p ↔ Equations.Valid V K n p := by
  refine ⟨?_,?_⟩ <;> rintro ⟨h,⟨S,b⟩,w⟩ <;> refine ⟨h,⟨S,b⟩,fun i t => ?_⟩
  · rw [ev_map b t]
    exact w i t
  have u := w i t
  rw [ev_map b t] at u
  exact u

theorem reads (b : ∀ k, V.mem k K → ∀ x y, V.mem x X → V.mem y X → μ k x y = ν k x y)
    (u : Valid V.toSets K n p) (h : V.Map v V.omega X) :
    Reads V.toSets K X o μ v r n p ↔ Equations.Reads V K X o ν v r n p := by
  obtain ⟨q,⟨S,d⟩,_⟩ := u
  apply and_congr_right
  intro g
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [ev_map d hi,ev_map g hi]
  unfold Step Equations.Step
  apply or_congr Iff.rfl
  apply or_congr
  · apply exists_congr
    intro j
    apply and_congr_right
    intro hj
    rw [ev_map h hj]
  apply exists_congr
  intro l
  apply exists_congr
  intro a
  apply exists_congr
  intro c
  apply and_congr_right
  intro hl
  apply and_congr_right
  intro ha
  apply and_congr_right
  intro hc
  have x := V.omega_ord.2.1 _ q _ hi _ ha
  have y := V.omega_ord.2.1 _ q _ hi _ hc
  rw [ev_map g x,ev_map g y,b _ hl _ _ (g.2 _ x).1 (g.2 _ y).1]

theorem equations (b : ∀ k, V.mem k K → ∀ x y, V.mem x X → V.mem y X → μ k x y = ν k x y) :
    Satisfies V.toSets K E X o μ ↔ Equations.Satisfies V K E X o ν := by
  constructor
  · intro h n p i j z u v w f g a r
    rw [ev_map r.1 v,ev_map r.1 w]
    have q := valid.mpr u
    exact h n p i j z q v w f g a ((reads b q a).mpr r)
  intro h n p i j z u v w f g a r
  have e := h n p i j z (valid.mp u) v w f g a ((reads b u a).mp r)
  rw [ev_map r.1 v,ev_map r.1 w] at e
  exact e

theorem table_map : Table V.toSets X M ↔ V.Map M (sq V X) X := by
  refine ⟨?_,fun a => ⟨_,cross_spec V _ _,a⟩⟩
  rintro ⟨B,h,m⟩
  have e := V.laws.ext B (sq V X) (fun t => (h t).trans (cross_spec V X X t).symm)
  exact e ▸ m

theorem tableDF (b : Table V.toSets X M) (hx : V.mem x X) (hy : V.mem y X) :
    V.productAt M x y = mul V (V.ordered X M) x y := by
  rw [mul,π₁_pair,ev_map (table_map.mp b) (pair_mem hx hy)]
  rfl

end Language
end Interval
end IU1636.Relative
