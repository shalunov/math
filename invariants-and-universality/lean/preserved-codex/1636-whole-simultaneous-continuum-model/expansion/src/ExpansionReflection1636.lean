import ExpansionLaws1636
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

structure ReflectsOps (V : ZFCModel.{0}) (K L X o Y d I : V.obj)
    (μ ν : V.obj → V.obj → V.obj → V.obj) (φ : V.obj → V.obj → V.obj) : Prop where
  alphabet : Alphabet V.toSets K L
  cl : Equations.Closed V L Y ν
  zz : V.mem d Y
  into : ∀ ⦃i x⦄, V.mem i I → V.mem x Y → V.mem (φ i x) X
  atZero : ∀ ⦃i⦄, V.mem i I → φ i d = o
  slot : ∀ ⦃i k x y⦄, V.mem i I → V.mem k L → V.mem x Y → V.mem y Y →
    φ i (ν k x y) = μ k (φ i x) (φ i y)
  ext : ∀ ⦃x y⦄, V.mem x Y → V.mem y Y → (∀ i, V.mem i I → φ i x = φ i y) → x = y

namespace ReflectsOps
variable {φ : V.obj → V.obj → V.obj} (rr : ReflectsOps V K L X o Y d I μ ν φ)
include rr
theorem mul : V.mem V.empty L := (rr.alphabet _).mpr (.inl rfl)
theorem plus : V.mem V.one L := (rr.alphabet _).mpr (.inr (.inl rfl))
theorem neg : V.mem V.two L := (rr.alphabet _).mpr (.inr (.inr (.inl rfl)))
theorem scalar (p : V.mem a K) : V.mem (V.ordered V.empty a) L :=
  (rr.alphabet _).mpr (.inr (.inr (.inr ⟨a,p,rfl⟩)))
end ReflectsOps

theorem compare (s : Alphabet V.toSets K L) (h : V.mem o X) (c : Equations.Closed V L X ν)
    (m : ∀ ⦃l x y⦄, V.mem l L → V.mem x X → V.mem y X → ν l x y = μ l x y) :
    ReflectsOps V K L X o X o V.one μ ν (fun _ x => x) where
  alphabet := s
  cl := c
  zz := h
  into := fun _ _ _ a => a
  atZero := fun _ _ => rfl
  slot := fun _ _ _ _ _ a b d => m a b d
  ext := fun _ _ _ _ f => f _ ((V.mem_succ _ _).mpr (.inr rfl))

end Expansion
end Interval
end IU1636.Relative
