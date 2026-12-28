import DerivationBracket1636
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

theorem transport {φ : V.obj → V.obj → V.obj} (r : ReflectsOps V K L X o Y d I μ ν φ)
    (g : Field V.toSets K A B z e) (h : Linear V.toSets K A B e X μ) :
    Linear V.toSets K A B e Y ν := by
  have he := g.2.2.2.1
  refine ⟨?_,?_,?_,?_⟩
  · intro a x y ha hx hy
    apply r.ext (r.cl _ (r.scalar ha) hx hy) (r.cl _ (r.scalar ha) hx hx)
    intro i hi
    rw [r.slot hi (r.scalar ha) hx hy,r.slot hi (r.scalar ha) hx hx]
    exact h.1 _ _ _ ha (r.into hi hx) (r.into hi hy)
  · intro x hx
    apply r.ext (r.cl _ (r.scalar he) hx hx) hx
    intro i hi
    rw [r.slot hi (r.scalar he) hx hx]
    exact h.2.1 _ (r.into hi hx)
  · intro a b x ha hb hx
    have ax := r.cl _ (r.scalar ha) hx hx
    have bx := r.cl _ (r.scalar hb) hx hx
    have mab := r.scalar (field_closed g.2.1 ha hb)
    have pab := r.scalar (field_closed g.1 ha hb)
    constructor
    · apply r.ext (r.cl _ mab hx hx) (r.cl _ (r.scalar ha) bx bx)
      intro i hi
      rw [r.slot hi mab hx hx,r.slot hi (r.scalar ha) bx bx,r.slot hi (r.scalar hb) hx hx]
      exact (h.2.2.1 _ _ _ ha hb (r.into hi hx)).1
    apply r.ext (r.cl _ pab hx hx) (r.cl _ r.plus ax bx)
    intro i hi
    rw [r.slot hi pab hx hx,r.slot hi r.plus ax bx,r.slot hi (r.scalar ha) hx hx,
        r.slot hi (r.scalar hb) hx hx]
    exact (h.2.2.1 _ _ _ ha hb (r.into hi hx)).2
  intro a x y ha hx hy
  have ax := r.cl _ (r.scalar ha) hx hx
  have ay := r.cl _ (r.scalar ha) hy hy
  have m := r.cl _ r.mul hx hy
  have p := r.cl _ r.plus hx hy
  refine ⟨?_,?_,?_⟩
  · apply r.ext (r.cl _ (r.scalar ha) p p) (r.cl _ r.plus ax ay)
    intro i hi
    rw [r.slot hi (r.scalar ha) p p,r.slot hi r.plus hx hy,r.slot hi r.plus ax ay,
        r.slot hi (r.scalar ha) hx hx,r.slot hi (r.scalar ha) hy hy]
    exact (h.2.2.2 _ _ _ ha (r.into hi hx) (r.into hi hy)).1
  · apply r.ext (r.cl _ r.mul ax hy) (r.cl _ (r.scalar ha) m m)
    intro i hi
    rw [r.slot hi r.mul ax hy,r.slot hi (r.scalar ha) hx hx,r.slot hi (r.scalar ha) m m,
      r.slot hi r.mul hx hy]
    exact (h.2.2.2 _ _ _ ha (r.into hi hx) (r.into hi hy)).2.1
  apply r.ext (r.cl _ r.mul hx ay) (r.cl _ (r.scalar ha) m m)
  intro i hi
  rw [r.slot hi r.mul hx ay,r.slot hi (r.scalar ha) hy hy,r.slot hi (r.scalar ha) m m,
      r.slot hi r.mul hx hy]
  exact (h.2.2.2 _ _ _ ha (r.into hi hx) (r.into hi hy)).2.2

end Derivation
end Interval
end IU1636.Relative
