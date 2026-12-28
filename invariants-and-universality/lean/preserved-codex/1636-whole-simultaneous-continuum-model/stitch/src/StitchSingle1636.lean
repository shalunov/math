import StitchConjugate1636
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
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Stitch
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic
open Cosets
open scoped commutatorElement
variable {R' S' F' L' P' : Point G → Point H → Prop} {u' v' w' : Point H}

def Meets (F S : Point G → Point H → Prop) :=
  ∀ x y, S x y → ∀ R, Below R S → ¬ R x y → Single (Closure F R) →
    Respects (Closure F R) x y

theorem complete (d : Formula F') (p : Plane F') (j : Single F') (b : Formula S')
    (c : Compatible F' (Closure F' S')) (m : Meets F' S') :
    Single (Closure F' S') := by
  obtain ⟨R,u,w,h,k⟩ := maximal d p j b
  have a : Below S' R := by
    intro x y e
    by_contra n
    let T (z v) := R z v ∨ (z=x ∧ v=y)
    have t : Formula T := fun g i => (u g i).either
      ((IU16410.DP.eqG g (DG.const _ _)).both (IU16410.DP.eqG i (DG.const _ _)))
    have sub : Below T S' := by
      rintro z v (r|⟨rfl,rfl⟩)
      · exact w _ _ r
      exact e
    have q := Closure.plane F' R
    have l : Plane (Adjoin (Closure F' R) x y) :=
      adjoin (Closure.formula d b) (Closure.plane _ _) q (Closure.mono w)
        (fun i j s r g f => Closure.base (c i j s r g f)) (Closure.seed e)
    have f : Below (Closure F' T) (Adjoin (Closure F' R) x y) := by
      apply Closure.le (Adjoin.formula (Closure.formula d u) x y) l
        (fun i j a => Adjoin.le x y (Closure.base a))
      rintro i j (r|⟨rfl,rfl⟩)
      · exact Adjoin.le _ _ (Closure.seed r)
      exact Adjoin.new q _ _
    have s : Single (Closure F' T) := fun _ r => Adjoin.single q (m x y e R w n h) _ (f _ _ r)
    exact n (k T t sub s (fun _ _ r => .inl r) x y (.inr ⟨rfl,rfl⟩))
  exact fun _ r => h _ (Closure.mono a _ _ r)

def Off (S : Point G → Point H → Prop) (x : Point G) (y : Point H) (a : Point G) :=
  ∃ b, S a b ∧ ¬ (a=x ∧ b=y)

def Separate (K : Point G → Prop) (S : Point G → Point H → Prop) :=
  ∀ x y, S x y → ∀ n, Span K (Off S x y) (power x n) → K (power x n)

def Powers (K : Point G → Prop) (F S : Point G → Point H → Prop) :=
  ∀ x y, S x y → ∀ n, K (power x n) → F (power x n) (power y n)

theorem restrict_source (g : Cyclic.Group B') (a : ∀ x y, F' x y → B' x)
    (b : ∀ x y, S' x y → B' x) (e : Closure F' S' x' u') : B' x' := by
  let R (x : Point G) (_ : Point H) := B' x
  have p : Plane R := ⟨g.one,fun _ _ _ _ l t => g.times l t,fun _ _ => g.inv⟩
  exact Closure.le (R':=R) (fun i _ => g.1 i) p a b _ _ e

theorem meetings (d : Definable K') (b : Formula S') (g : ∀ x y, F' x y → K' x)
    (a : Separate K' S') (t : Powers K' F' S') : Meets F' S' := by
  intro x y u R r n j i v h
  have o : Definable (Off S' x y) := by
    intro _ _ _ f
    apply IU16410.DP.exG
    exact (b f.up (DG.read (DF.here _))).both
      ((IU16410.DP.eqG f.up (DG.const _ _)).both (by expo1636)).neg
  have m : Span K' (Off S' x y) (power x i) := by
    apply restrict_source (span_group d o) (fun _ _ e => Cyclic.seed (.inl (g _ _ e))) _ h
    exact fun z w e => Cyclic.seed (.inr ⟨w,r _ _ e,fun l => n (l.1 ▸ l.2 ▸ e)⟩)
  exact (Closure.plane _ _).equal j h (Closure.base (t x y u i (a x y u i m)))
end Stitch
end Interval
end IU1636.Relative
