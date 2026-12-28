import QuadraticTable1636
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
variable {C' : Layout P X Y}

theorem Retraction.factor (r' : Retraction C' r) (u : Linear P Q α)
    (h : ∀ y, V.mem y Y → α (C'.val y) = Q.O) :
    ∀ ⦃x⦄, V.mem x P.X → α (V.ev r x) = α x :=
  C'.ext (u.compose r'.lin) u (fun _ m => congrArg _ (r'.gen m))
    (fun _ m => (congrArg _ (r'.val m)).trans (u.zero.trans (h _ m).symm))

theorem Realizes.range (a : Realizes C' γ δ) (r' : Retraction C' r)
    (h : ∀ x y, V.mem x X → V.mem y X → V.ev r (δ x y) = P.O) :
    ∀ ⦃x y⦄, V.mem x P.X → V.mem y P.X → V.ev r (γ x y) = P.O := by
  intro x y u v
  have l : ∀ i, V.mem i X → ∀ ⦃z⦄, V.mem z P.X → V.ev r (γ (C'.gen i) z) = P.O := by
    intro i m
    have t := C'.gen_mem m
    exact C'.ext (r'.lin.compose (a.right t)) (Linear.constant P P)
      (fun j k => (congrArg _ (a.table m k)).trans (h i j m k))
      (fun _ k => (congrArg _ (a.killR t k)).trans r'.lin.zero)
  exact C'.ext (r'.lin.compose (a.left v)) (Linear.constant P P)
    (fun i m => l _ m v) (fun _ k => (congrArg _ (a.killL k v)).trans r'.lin.zero) u

structure TripleFree (P : Space s) (γ : V.obj → V.obj → V.obj) : Prop
    extends Bilinear P P P γ where
  xyz : ∀ ⦃x y z⦄, V.mem x P.X → V.mem y P.X → V.mem z P.X → γ (γ x y) z = P.O
  zxy : ∀ ⦃x y z⦄, V.mem x P.X → V.mem y P.X → V.mem z P.X → γ z (γ x y) = P.O

theorem Realizes.nil (a : Realizes C' γ δ) (r' : Retraction C' r)
    (h : ∀ x y, V.mem x X → V.mem y X → V.ev r (δ x y) = P.O) : TripleFree P γ := by
  refine ⟨a.toBilinear,?_,?_⟩
  · intro x y z u v w
    have t := r'.factor (a.left w) (fun _ m => a.killL m w) ((a.right u).into v)
    rw [a.range r' h u v] at t
    exact t.symm.trans (a.left w).zero
  intro x y z u v w
  have t := r'.factor (a.right w) (fun _ m => a.killR w m) ((a.right u).into v)
  rw [a.range r' h u v] at t
  exact t.symm.trans (a.right w).zero

end Quadratic
end Interval
end IU1636.Relative
