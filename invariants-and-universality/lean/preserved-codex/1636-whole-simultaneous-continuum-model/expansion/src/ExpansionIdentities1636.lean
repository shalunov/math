import ExpansionReflection1636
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
namespace Expansion
open Multiplication Language
open IU16410 (Sets)
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

theorem reflect {φ : V.obj → V.obj → V.obj} (r : ReflectsOps V K L X o Y d I μ ν φ)
    (g : Ground V.toSets K A B e) (laws : Laws V.toSets K A B e X o μ) :
    Laws V.toSets K A B e Y d ν := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y z hx hy hz
    have h := laws.1
    apply r.ext (r.cl _ r.plus (r.cl _ r.plus hx hy) hz) (r.cl _ r.plus hx (r.cl _ r.plus hy hz))
    intro i hi
    exact Eq.trans ((r.slot hi r.plus (r.cl _ r.plus hx hy) hz).trans (congrArg₂ (μ V.one) ((r.slot hi r.plus hx hy).trans (congrArg₂ (μ V.one) rfl rfl)) rfl)) (Eq.trans (h (φ i x) (φ i y) (φ i z) (r.into hi hx) (r.into hi hy) (r.into hi hz)) (Eq.symm ((r.slot hi r.plus hx (r.cl _ r.plus hy hz)).trans (congrArg₂ (μ V.one) rfl ((r.slot hi r.plus hy hz).trans (congrArg₂ (μ V.one) rfl rfl))))))
  · intro x y hx hy
    have h := laws.2.1
    apply r.ext (r.cl _ r.plus hx hy) (r.cl _ r.plus hy hx)
    intro i hi
    exact Eq.trans ((r.slot hi r.plus hx hy).trans (congrArg₂ (μ V.one) rfl rfl)) (Eq.trans (h (φ i x) (φ i y) (r.into hi hx) (r.into hi hy)) (Eq.symm ((r.slot hi r.plus hy hx).trans (congrArg₂ (μ V.one) rfl rfl))))
  · intro x hx
    have h := laws.2.2.1
    apply r.ext (r.cl _ r.plus hx r.zz) hx
    intro i hi
    exact Eq.trans ((r.slot hi r.plus hx r.zz).trans (congrArg₂ (μ V.one) rfl (r.atZero hi))) (Eq.trans (h (φ i x) (r.into hi hx)) (Eq.symm rfl))
  · intro x y hx hy
    have h := laws.2.2.2.1
    apply r.ext (r.cl _ r.neg hx hy) (r.cl _ r.neg hx hx)
    intro i hi
    exact Eq.trans ((r.slot hi r.neg hx hy).trans (congrArg₂ (μ V.two) rfl rfl)) (Eq.trans (h (φ i x) (φ i y) (r.into hi hx) (r.into hi hy)) (Eq.symm ((r.slot hi r.neg hx hx).trans (congrArg₂ (μ V.two) rfl rfl))))
  · intro x hx
    have h := laws.2.2.2.2.1
    apply r.ext (r.cl _ r.plus hx (r.cl _ r.neg hx hx)) r.zz
    intro i hi
    exact Eq.trans ((r.slot hi r.plus hx (r.cl _ r.neg hx hx)).trans (congrArg₂ (μ V.one) rfl ((r.slot hi r.neg hx hx).trans (congrArg₂ (μ V.two) rfl rfl)))) (Eq.trans (h (φ i x) (r.into hi hx)) (Eq.symm (r.atZero hi)))
  · intro x y z hx hy hz
    have h := laws.2.2.2.2.2.1
    apply r.ext (r.cl _ r.mul hx (r.cl _ r.plus hy hz)) (r.cl _ r.plus (r.cl _ r.mul hx hy) (r.cl _ r.mul hx hz))
    intro i hi
    exact Eq.trans ((r.slot hi r.mul hx (r.cl _ r.plus hy hz)).trans (congrArg₂ (μ V.empty) rfl ((r.slot hi r.plus hy hz).trans (congrArg₂ (μ V.one) rfl rfl)))) (Eq.trans (h (φ i x) (φ i y) (φ i z) (r.into hi hx) (r.into hi hy) (r.into hi hz)) (Eq.symm ((r.slot hi r.plus (r.cl _ r.mul hx hy) (r.cl _ r.mul hx hz)).trans (congrArg₂ (μ V.one) ((r.slot hi r.mul hx hy).trans (congrArg₂ (μ V.empty) rfl rfl)) ((r.slot hi r.mul hx hz).trans (congrArg₂ (μ V.empty) rfl rfl))))))
  · intro x y z hx hy hz
    have h := laws.2.2.2.2.2.2.1
    apply r.ext (r.cl _ r.mul (r.cl _ r.plus hx hy) hz) (r.cl _ r.plus (r.cl _ r.mul hx hz) (r.cl _ r.mul hy hz))
    intro i hi
    exact Eq.trans ((r.slot hi r.mul (r.cl _ r.plus hx hy) hz).trans (congrArg₂ (μ V.empty) ((r.slot hi r.plus hx hy).trans (congrArg₂ (μ V.one) rfl rfl)) rfl)) (Eq.trans (h (φ i x) (φ i y) (φ i z) (r.into hi hx) (r.into hi hy) (r.into hi hz)) (Eq.symm ((r.slot hi r.plus (r.cl _ r.mul hx hz) (r.cl _ r.mul hy hz)).trans (congrArg₂ (μ V.one) ((r.slot hi r.mul hx hz).trans (congrArg₂ (μ V.empty) rfl rfl)) ((r.slot hi r.mul hy hz).trans (congrArg₂ (μ V.empty) rfl rfl))))))
  · intro x y z hx hy hz
    have h := laws.2.2.2.2.2.2.2.1
    apply r.ext (r.cl _ r.mul (r.cl _ r.mul hx hy) hz) (r.cl _ r.mul hx (r.cl _ r.mul hy hz))
    intro i hi
    exact Eq.trans ((r.slot hi r.mul (r.cl _ r.mul hx hy) hz).trans (congrArg₂ (μ V.empty) ((r.slot hi r.mul hx hy).trans (congrArg₂ (μ V.empty) rfl rfl)) rfl)) (Eq.trans (h (φ i x) (φ i y) (φ i z) (r.into hi hx) (r.into hi hy) (r.into hi hz)) (Eq.symm ((r.slot hi r.mul hx (r.cl _ r.mul hy hz)).trans (congrArg₂ (μ V.empty) rfl ((r.slot hi r.mul hy hz).trans (congrArg₂ (μ V.empty) rfl rfl))))))
  · intro a x y ha hx hy
    have h := laws.2.2.2.2.2.2.2.2.1
    apply r.ext (r.cl _ (r.scalar ha) hx hy) (r.cl _ (r.scalar ha) hx hx)
    intro i hi
    exact Eq.trans ((r.slot hi (r.scalar ha) hx hy).trans (congrArg₂ (μ (V.ordered V.empty a)) rfl rfl)) (Eq.trans (h a (φ i x) (φ i y) ha (r.into hi hx) (r.into hi hy)) (Eq.symm ((r.slot hi (r.scalar ha) hx hx).trans (congrArg₂ (μ (V.ordered V.empty a)) rfl rfl))))
  · intro x he hx
    have h := laws.2.2.2.2.2.2.2.2.2.1
    apply r.ext (r.cl _ (r.scalar he) hx hx) hx
    intro i hi
    exact Eq.trans ((r.slot hi (r.scalar he) hx hx).trans (congrArg₂ (μ (V.ordered V.empty e)) rfl rfl)) (Eq.trans (h (φ i x) he (r.into hi hx)) (Eq.symm rfl))
  · intro a b x ha hb hx
    have h := laws.2.2.2.2.2.2.2.2.2.2.1
    apply r.ext (r.cl _ (r.scalar (field_closed (tables_of g ha).2 ha hb)) hx hx) (r.cl _ (r.scalar ha) (r.cl _ (r.scalar hb) hx hx) (r.cl _ (r.scalar hb) hx hx))
    intro i hi
    exact Eq.trans ((r.slot hi (r.scalar (field_closed (tables_of g ha).2 ha hb)) hx hx).trans (congrArg₂ (μ (V.ordered V.empty (V.productAt B a b))) rfl rfl)) (Eq.trans (h a b (φ i x) ha hb (r.into hi hx)) (Eq.symm ((r.slot hi (r.scalar ha) (r.cl _ (r.scalar hb) hx hx) (r.cl _ (r.scalar hb) hx hx)).trans (congrArg₂ (μ (V.ordered V.empty a)) ((r.slot hi (r.scalar hb) hx hx).trans (congrArg₂ (μ (V.ordered V.empty b)) rfl rfl)) ((r.slot hi (r.scalar hb) hx hx).trans (congrArg₂ (μ (V.ordered V.empty b)) rfl rfl))))))
  · intro a b x ha hb hx
    have h := laws.2.2.2.2.2.2.2.2.2.2.2.1
    apply r.ext (r.cl _ (r.scalar (field_closed (tables_of g ha).1 ha hb)) hx hx) (r.cl _ r.plus (r.cl _ (r.scalar ha) hx hx) (r.cl _ (r.scalar hb) hx hx))
    intro i hi
    exact Eq.trans ((r.slot hi (r.scalar (field_closed (tables_of g ha).1 ha hb)) hx hx).trans (congrArg₂ (μ (V.ordered V.empty (V.productAt A a b))) rfl rfl)) (Eq.trans (h a b (φ i x) ha hb (r.into hi hx)) (Eq.symm ((r.slot hi r.plus (r.cl _ (r.scalar ha) hx hx) (r.cl _ (r.scalar hb) hx hx)).trans (congrArg₂ (μ V.one) ((r.slot hi (r.scalar ha) hx hx).trans (congrArg₂ (μ (V.ordered V.empty a)) rfl rfl)) ((r.slot hi (r.scalar hb) hx hx).trans (congrArg₂ (μ (V.ordered V.empty b)) rfl rfl))))))
  · intro a x y ha hx hy
    have h := laws.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply r.ext (r.cl _ (r.scalar ha) (r.cl _ r.plus hx hy) (r.cl _ r.plus hx hy)) (r.cl _ r.plus (r.cl _ (r.scalar ha) hx hx) (r.cl _ (r.scalar ha) hy hy))
    intro i hi
    exact Eq.trans ((r.slot hi (r.scalar ha) (r.cl _ r.plus hx hy) (r.cl _ r.plus hx hy)).trans (congrArg₂ (μ (V.ordered V.empty a)) ((r.slot hi r.plus hx hy).trans (congrArg₂ (μ V.one) rfl rfl)) ((r.slot hi r.plus hx hy).trans (congrArg₂ (μ V.one) rfl rfl)))) (Eq.trans (h a (φ i x) (φ i y) ha (r.into hi hx) (r.into hi hy)) (Eq.symm ((r.slot hi r.plus (r.cl _ (r.scalar ha) hx hx) (r.cl _ (r.scalar ha) hy hy)).trans (congrArg₂ (μ V.one) ((r.slot hi (r.scalar ha) hx hx).trans (congrArg₂ (μ (V.ordered V.empty a)) rfl rfl)) ((r.slot hi (r.scalar ha) hy hy).trans (congrArg₂ (μ (V.ordered V.empty a)) rfl rfl))))))
  · intro a x y ha hx hy
    have h := laws.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply r.ext (r.cl _ r.mul (r.cl _ (r.scalar ha) hx hx) hy) (r.cl _ (r.scalar ha) (r.cl _ r.mul hx hy) (r.cl _ r.mul hx hy))
    intro i hi
    exact Eq.trans ((r.slot hi r.mul (r.cl _ (r.scalar ha) hx hx) hy).trans (congrArg₂ (μ V.empty) ((r.slot hi (r.scalar ha) hx hx).trans (congrArg₂ (μ (V.ordered V.empty a)) rfl rfl)) rfl)) (Eq.trans (h a (φ i x) (φ i y) ha (r.into hi hx) (r.into hi hy)) (Eq.symm ((r.slot hi (r.scalar ha) (r.cl _ r.mul hx hy) (r.cl _ r.mul hx hy)).trans (congrArg₂ (μ (V.ordered V.empty a)) ((r.slot hi r.mul hx hy).trans (congrArg₂ (μ V.empty) rfl rfl)) ((r.slot hi r.mul hx hy).trans (congrArg₂ (μ V.empty) rfl rfl))))))
  · intro a x y ha hx hy
    have h := laws.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    apply r.ext (r.cl _ r.mul hx (r.cl _ (r.scalar ha) hy hy)) (r.cl _ (r.scalar ha) (r.cl _ r.mul hx hy) (r.cl _ r.mul hx hy))
    intro i hi
    exact Eq.trans ((r.slot hi r.mul hx (r.cl _ (r.scalar ha) hy hy)).trans (congrArg₂ (μ V.empty) rfl ((r.slot hi (r.scalar ha) hy hy).trans (congrArg₂ (μ (V.ordered V.empty a)) rfl rfl)))) (Eq.trans (h a (φ i x) (φ i y) ha (r.into hi hx) (r.into hi hy)) (Eq.symm ((r.slot hi (r.scalar ha) (r.cl _ r.mul hx hy) (r.cl _ r.mul hx hy)).trans (congrArg₂ (μ (V.ordered V.empty a)) ((r.slot hi r.mul hx hy).trans (congrArg₂ (μ V.empty) rfl rfl)) ((r.slot hi r.mul hx hy).trans (congrArg₂ (μ V.empty) rfl rfl))))))
end Expansion
end Interval
end IU1636.Relative
