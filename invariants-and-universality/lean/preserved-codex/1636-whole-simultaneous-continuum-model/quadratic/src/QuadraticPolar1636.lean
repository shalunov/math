import QuadraticCriterion1636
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
variable {R' : Free P}

def Blend (Q : Space s) (γ : V.obj → V.obj → V.obj) (a b x y : V.obj) :=
  Q.plus (Q.scale a (γ x y)) (Q.scale b (γ y x))

theorem blend (d : Bilinear Q Q Q γ) (u : V.mem a s.base) (v : V.mem b s.base) :
    Bilinear Q Q Q (Blend Q γ a b) :=
  ⟨fun x y => Q.dp (Q.ds (DF.const _ _) (d.df x y)) (Q.ds (DF.const _ _) (d.df y x)),
    fun _ m => ((d.left m).scale u).sum ((d.right m).scale v),
    fun _ m => ((d.right m).scale u).sum ((d.left m).scale v)⟩

theorem zero_bilinear (Q : Space s) : Bilinear Q Q Q (fun _ _ => Q.O) :=
  ⟨fun _ _ => DF.const _ _,fun _ _ => Linear.constant _ _,fun _ _ => Linear.constant _ _⟩

theorem blend_all (m : Basis Q I J f) (d : Bilinear Q Q Q γ) (u : V.mem a s.base) (v : V.mem b s.base)
    (h : ∀ i j, V.mem i J → V.mem j J → Blend Q γ a b (V.ev f i) (V.ev f j) = Q.O) :
    ∀ ⦃x y⦄, V.mem x Q.X → V.mem y Q.X → Blend Q γ a b x y = Q.O :=
  m.ext₂ m (blend d u v) (zero_bilinear Q) h

theorem polar_all (m : Basis Q I J f) (d : Bilinear Q Q Q γ) (u : V.mem a s.base)
    (k : ∀ i, V.mem i J → Q.scale a (γ (V.ev f i) (V.ev f i)) = Q.O)
    (h : ∀ ⦃x y⦄, V.mem x Q.X → V.mem y Q.X → Blend Q γ a a x y = Q.O) :
    ∀ ⦃x⦄, V.mem x Q.X → Q.scale a (γ x x) = Q.O := by
  refine m.spans.ind (r:=fun x => Q.scale a (γ x x) = Q.O)
    (DP.eq (Q.ds (DF.const _ _) (d.df (DF.input _) (DF.input _))) (DF.const _ _))
    ?_ ?_ ?_ (fun i j => ⟨m.mem j,k i j⟩)
  · rw [(d.right Q.zero).zero,Q.sz u]
  · intro x y p q l r
    have i := (d.right p).into p
    have j := (d.right p).into q
    have v := (d.right q).into p
    have w := (d.right q).into q
    have b : Q.plus (Q.scale a (γ x y)) (Q.scale a (γ y x)) = Q.O := h p q
    change Q.scale a (γ x x) = Q.O at l
    change Q.scale a (γ y y) = Q.O at r
    change Q.scale a (γ (Q.plus x y) (Q.plus x y)) = Q.O
    rw [(d.left (Q.add p q)).add p q,(d.right p).add p q,(d.right q).add p q,
      Q.dist u (Q.add i j) (Q.add v w),Q.dist u i j,Q.dist u v w,l,r,Q.left (Q.smul u j),
      Q.right (Q.smul u v),b]
  intro k x b p l
  have j := (d.right p).into p
  have e (x) (h : V.mem x Q.X) : Q.scale a (Q.scale k x) = Q.scale k (Q.scale a x) := by
    rw [←Q.prod u b h,←Q.prod b u h,show s.mul a k = s.mul k a from (s.ok.2.2.2.2.2.2.1 _ _ u b).2]
  change Q.scale a (γ x x) = Q.O at l
  change Q.scale a (γ (Q.scale k x) (Q.scale k x)) = Q.O
  rw [(d.left (Q.smul b p)).smul b p,(d.right p).smul b p,e _ (Q.smul b j),e _ j,l,Q.sz b,Q.sz b]

end Quadratic
end Interval
end IU1636.Relative
