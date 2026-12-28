import PaletteMatrix1636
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
namespace Palette
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier} {P₃ : Presentation V D'.carrier}
variable {φ : V.obj → Point G} {ψ' : V.obj → Point H}
variable {b₁ : V.AtMost G.carrier V.omega} {b₂ : V.AtMost H.carrier V.omega}
variable {space : ∀ f, V.mem f X ↔ V.Map f (Inputs G H) D'.carrier}
variable {m' : Matrix I J G H D'} {M' : Matrix (Tag V) (Tag V) G H D'}
open Cyclic
variable {B' : Sparse.Sum G I} {C' : Sparse.Sum H I} 
variable {B₁ : Sparse.Sum G J} {C₁ : Sparse.Sum H J}
variable {B₂ : Sparse.Sum G (Tag V)} {C₂ : Sparse.Sum H (Tag V)}

theorem free (B : Sparse.Sum G I) (a : Abelian H)
    {φ : V.obj → Point G → Point H} (d : Coefficients φ) (p : Preserves I φ) :
    ∃ q : Arrow B.H H, ∀ i, V.mem i I → ∀ x, q.val (B.atom i x) = φ i x := by
  obtain ⟨F⟩ := direct_sum a I
  obtain ⟨O⟩ := operator F a
  exact ⟨Fold.lift B O d p,fun _ u => Fold.atom _ _ d p u⟩

theorem relabel (B : Sparse.Sum G I) (C : Sparse.Sum G J)
    (m : V.Map f I J) (e : V.InjOn f I) :
    ∃ q : Arrow B.H C.H, Function.Injective q.val ∧ ∀ i, V.mem i I → ∀ x,
      q.val (B.atom i x) = C.atom (V.ev f i) x := by
  obtain ⟨q,h⟩ := free B C.abelian (φ:=fun i x => C.atom (V.ev f i) x)
    (fun i x => C.atomD ((DF.const _ _).ev i) x) (fun _ _ => C.atom_mul _)
  refine ⟨q,?_,h⟩
  have t (i) (a : V.mem i I) (x : Point B.H) :
      C.get (q.val x) (V.ev f i) = B.get x i := by
    let u : Arrow B.H G := ⟨fun x => C.get (q.val x) (V.ev f i),
      fun w => C.df (q.df w) (DF.const _ _),fun x y => by rw [q.times,C.times (ev_mem m a)]⟩
    let v : Arrow B.H G := ⟨fun x => B.get x i,fun w => B.df w (DF.const _ _),B.times a⟩
    refine Fold.unique (B':=B) (q:=u) (r:=v) ?_ x
    intro j b y
    change C.get (q.val (B.atom j y)) (V.ev f i) = B.get _ i
    rw [h _ b,C.at_atom _ _ (ev_mem m a),B.at_atom _ _ a,
      show V.ev f i = V.ev f j ↔ i = j from ⟨ev_inj m e a b,congrArg (V.ev f)⟩]
  intro x y g
  exact B.ext fun _ a => (t _ a x).symm.trans ((congrArg (fun z => C.get z _) g).trans (t _ a y))
end Palette
end Interval
end IU1636.Relative
