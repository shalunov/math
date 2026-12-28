import QuadraticLayout1636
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

structure Realizes (D : Layout P X Y) (γ δ : V.obj → V.obj → V.obj) : Prop
    extends Bilinear P P P γ where
  table : ∀ ⦃x y⦄, V.mem x X → V.mem y X → γ (D.gen x) (D.gen y) = δ x y
  killL : ∀ ⦃x y⦄, V.mem x Y → V.mem y P.X → γ (D.val x) y = P.O
  killR : ∀ ⦃x y⦄, V.mem x P.X → V.mem y Y → γ x (D.val y) = P.O

namespace Layout
variable (D : Layout P X Y)
def applyAt (δ : V.obj → V.obj → V.obj) (i j : V.obj) :=
  D.split (fun x => D.split (δ x) (fun _ => P.O) j) (fun _ => P.O) i
theorem applyDF (d : Binary V δ) : Binary V (D.applyAt δ) := by
  intro _ _ _ _ a b
  have l := (DF.const _ D.idx.dec).ev a
  have r := (DF.const _ D.idx.dec).ev b
  exact branch (DP.eq (fieldDF _ false l.up) (DF.const _ _))
    (branch (DP.eq (fieldDF _ false r.up) (DF.const _ _))
      (d (fieldDF _ true l) (fieldDF _ true r)) (DF.const _ _)) (DF.const _ _)

theorem table (d : Binary V δ) (u : ∀ x y, V.mem x X → V.mem y X → V.mem (δ x y) P.X) :
    ∃ γ, Realizes D γ δ := by
  have c (i j) (a : V.mem i D.idx.I) (b : V.mem j D.idx.I) : V.mem (D.applyAt δ i j) P.X := by
    unfold applyAt
    rcases D.idx.cases a with ⟨x,m,rfl⟩|⟨x,m,rfl⟩
    · rw [D.split_left _ _ m]
      rcases D.idx.cases b with ⟨y,n,rfl⟩|⟨y,n,rfl⟩
      · rw [D.split_left _ _ n]
        exact u _ _ m n
      rw [D.split_right _ _ n]
      exact P.zero
    rw [D.split_right _ _ m]
    exact P.zero
  obtain ⟨γ,v,e⟩ := D.basis.toBasis.bilinear (T':=P) D.basis.toBasis (D.applyDF d) c
  refine ⟨γ,v,?_,?_,?_⟩
  · intro x y a b
    rw [gen,gen,e _ _ (D.idx.first a) (D.idx.first b),applyAt,D.split_left _ _ a]
    exact D.split_left _ _ b
  · intro x y a b
    refine D.basis.toBasis.ext (v.right (D.val_mem a)) (Linear.constant P P) ?_ b
    intro j n
    exact (e _ _ (D.idx.last a) n).trans (D.split_right _ _ a)
  intro x y a b
  refine D.basis.toBasis.ext (v.left (D.val_mem b)) (Linear.constant P P) ?_ a
  intro i m
  refine (e _ _ m (D.idx.last b)).trans ?_
  unfold applyAt
  rcases D.idx.cases m with ⟨z,k,rfl⟩|⟨z,k,rfl⟩
  · rw [D.split_left _ _ k]
    exact D.split_right _ _ b
  exact D.split_right _ _ k
end Layout

structure Retraction (D : Layout P X Y) (r : V.obj) : Prop where
  lin : Linear P P (V.ev r)
  gen : ∀ ⦃x⦄, V.mem x X → V.ev r (D.gen x) = D.gen x
  val : ∀ ⦃y⦄, V.mem y Y → V.ev r (D.val y) = P.O

theorem retraction (D : Layout P X Y) : ∃ r, Retraction D r := by
  obtain ⟨r,h,t,k⟩ := D.prescribe (Q:=P) D.genDF (β:=fun _ => P.O)
    (fun _ => DF.const _ _) (fun _ m => D.gen_mem m) (fun _ _ => P.zero)
  exact ⟨r,h,fun _ => t _,fun _ => k _⟩

end Quadratic
end Interval
end IU1636.Relative
