import InterpolationUniform1636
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
namespace Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}

structure Bilinear (P Q T : Space s) (F : V.obj → V.obj → V.obj) : Prop where
  df : Binary V F
  left : ∀ ⦃y⦄, V.mem y Q.X → Linear P T (fun x => F x y)
  right : ∀ ⦃x⦄, V.mem x P.X → Linear Q T (F x)

theorem Basis.bilinear (a : Basis P I J f) (b : Basis Q K L g) (d : Binary V γ)
    (h : ∀ i j, V.mem i J → V.mem j L → V.mem (γ i j) T'.X) :
    ∃ F : V.obj → V.obj → V.obj, Bilinear P Q T' F ∧
      ∀ i j, V.mem i J → V.mem j L → F (V.ev f i) (V.ev g j) = γ i j := by
  obtain ⟨A,r,m,k⟩ := b.uniform (Q:=T') d h
  obtain ⟨B,t,c,u⟩ := a.uniform (Q:=T') (X:=Q.X) (γ:=fun y i => A i y) (fun x y => r y x)
    (fun _ _ x i => (m _ i).into x)
  refine ⟨fun x y => B y x,⟨fun x y => t y x,fun _ l => c _ l,?_⟩,?_⟩
  · intro x p
    refine ⟨fun y => t y (DF.const _ _),fun _ l => (c _ l).into p,?_,?_,?_⟩
    · exact a.ext (c _ Q.zero) (Linear.constant P T') (fun _ i =>
        (u _ _ Q.zero i).trans (m _ i).zero) p
    · intro y z q w
      refine a.ext (c _ (Q.add q w)) ((c _ q).sum (c _ w)) ?_ p
      intro i e
      exact (u _ _ (Q.add q w) e).trans (((m _ e).add q w).trans
        (congrArg₂ T'.plus (u _ _ q e).symm (u _ _ w e).symm))
    intro k y q w
    refine a.ext (c _ (Q.smul q w)) ((c _ w).scale q) ?_ p
    intro i e
    exact (u _ _ (Q.smul q w) e).trans (((m _ e).smul q w).trans
      (congrArg (T'.scale k) (u _ _ w e).symm))
  exact fun _ _ i j => (u _ _ (b.mem j) i).trans (k _ _ i j)

theorem Basis.ext₂ {δ : V.obj → V.obj → V.obj} (a : Basis P I J f) (b : Basis Q K L g)
    (d : Bilinear P Q T' γ) (e : Bilinear P Q T' δ)
    (h : ∀ i j, V.mem i J → V.mem j L → γ (V.ev f i) (V.ev g j) = δ (V.ev f i) (V.ev g j)) :
    ∀ ⦃x y⦄, V.mem x P.X → V.mem y Q.X → γ x y = δ x y :=
  fun _ _ p q => a.ext (d.left q) (e.left q) (fun i w =>
    b.ext (d.right (a.mem w)) (e.right (a.mem w)) (h i · w ·) q) p

end Interpolation
end Interval
end IU1636.Relative
