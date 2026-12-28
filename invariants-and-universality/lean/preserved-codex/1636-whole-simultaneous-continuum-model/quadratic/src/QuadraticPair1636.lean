import QuadraticBlocks1636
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
namespace Quadratic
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

theorem weighted (a : Axes P I f) (m : V.mem x P.X) (k : V.mem i I) (g : V.mem j I) :
    V.ev (P.scale (V.ev x i) (V.ev f i)) j = if j = i then V.ev x i else s.z := by
  have v := typed a k m
  rw [read_scale a g v (a.mem k),a.entry k g,dot]
  split
  · exact (line_scale v s.one).trans (s.ok.2.2.2.2.2.1 _ v).2.1
  exact (line s).sz v

theorem pair_piece (a : Axes P I f) (m : V.mem x P.X) (k : V.mem i I) (l : V.mem j I)
    (n : i ≠ j) (p : Piece P I B x (V.singleton (V.ev B i)) y)
    (h : ∀ t, V.mem t I → (V.ev B t = V.ev B i ↔ t = i ∨ t = j)) :
    y = P.plus (P.scale (V.ev x i) (V.ev f i)) (P.scale (V.ev x j) (V.ev f j)) := by
  have u := P.smul (typed a k m) (a.mem k)
  have v := P.smul (typed a l m) (a.mem l)
  apply ev_ext (a.maps p.1) (a.maps (P.add u v))
  intro t g
  rw [read_add a g u v,weighted a m k g,weighted a m l g]
  have e : V.mem (V.ev B t) (V.singleton (V.ev B i)) ↔ t = i ∨ t = j :=
    (V.singleton_iff_mem _ _).trans (h _ g)
  by_cases r : t = i
  · rw [ite_eq_left r,ite_eq_right (show t ≠ j from fun b => n (r.symm.trans b)),
      (p.2 _ g).1 (e.mpr (.inl r)),r]
    exact ((line s).right (typed a k m)).symm
  rw [ite_eq_right r]
  by_cases w : t = j
  · rw [ite_eq_left w,(p.2 _ g).1 (e.mpr (.inr w)),w]
    exact ((line s).left (typed a l m)).symm
  rw [ite_eq_right w,(p.2 _ g).2 (fun q => w ((e.mp q).resolve_left r))]
  exact ((line s).right (line s).zero).symm

theorem scalar_linear (a : Axes P I f) (k : V.mem i I) (v : V.mem y Q.X) :
    Linear P Q (fun x => Q.scale (V.ev x i) y) where
  df := fun d => Q.ds (d.ev (DF.const _ _)) (DF.const _ _)
  into := fun _ m => Q.smul (typed a k m) v
  zero := by rw [read_zero a k,Q.zs v]
  add := by
    intro x z u w
    rw [read_add a k u w,line_add (typed a k u) (typed a k w),Q.sum (typed a k u) (typed a k w) v]
  smul := by
    intro b x c u
    rw [read_scale a k c u,line_scale c (typed a k u),Q.prod c (typed a k u) v]

theorem scalar_at (a : Axes P I f) (k : V.mem i I) (l : V.mem j I) (v : V.mem y Q.X) :
    Q.scale (V.ev (V.ev f i) j) y = if j = i then y else Q.O := by
  rw [a.entry k l,dot]
  split
  · exact Q.unit v
  exact Q.zs v

end Quadratic
end Interval
end IU1636.Relative
