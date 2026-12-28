import TruncationPair1636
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
namespace Truncation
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
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
open Residue (multiples)
open Summands (Compatible)
variable {q' : Cosets.Quot (multiples G (n'*n')) H} {b : Point H}
variable {B' : Sparse.Sum G I} {M' : Matrix I I G G D}
variable {P₀ : Presentation V I} {P₄ : Presentation V D.carrier}

variable (B' : Sparse.Sum G I)
theorem vanish (q : Arrow B'.H D)
    (e : ∀ i, V.mem i I → ∀ y, power y n' = 1 → q.val (B'.atom i y) = 1)
    (x : Point B'.H) (p : power x n' = 1) : q.val x = 1 := by
  let S := support V I G.id x.v
  have b := ((B'.carrier _).mp x.mem).2
  have r : ∀ y, Fold.bounded B' S y → power y n' = 1 → q.val y = 1 := by
    refine Fold.induct (ρ:=fun U => ∀ y, Fold.bounded B' U y → power y n' = 1 → q.val y = 1)
      (IU16410.DP.allG ((Fold.boundedD _ (DF.input _).up (DG.read (DF.here _))).imp
        ((IU16410.DP.eqG (internal_power (DG.read (DF.here _)) (DN.const _ _)) (DG.const _ _)).imp
          (IU16410.DP.eqG (q.df (DG.read (DF.here _))) (DG.const _ _))))) ?_ ?_ (fun _ h => h) b
    · intro y h _
      rw [Fold.zero _ h,q.one]
    intro U i _ _ a _ ih y h c
    have k := (support_iff.mp a).1
    let t : Arrow B'.H G := ⟨fun y => B'.get y i,fun d => B'.df d (DF.const _ _),B'.times k⟩
    have m : power (B'.get y i) n' = 1 := (t.pow y n').symm.trans ((congrArg t.val c).trans t.one)
    have v : power (B'.atom i (B'.get y i)) n' = 1 :=
      ((B'.axis i).pow _ _).symm.trans ((congrArg (B'.axis i).val m).trans (B'.axis i).one)
    have f : power (Fold.remove B' i y) n' = 1 := by
      rw [Fold.remove,prod (B'.abelian _ _),c,Exponents.inv,v,inv_one,mul_one]
    have z := ih _ (Fold.reduce _ h) f
    rw [Fold.remove,q.times,q.inverse,e _ k _ m,inv_one,mul_one] at z
    exact z
  exact r x (fun _ h => h) p

theorem quiet_atoms (w : Bilinear B'.H B'.H D)
    (e : ∀ i, V.mem i I → ∀ j, V.mem j I → ∀ x y, power x n' = 1 → power y n' = 1 →
      w.val (B'.atom i x) (B'.atom j y) = 1) : Quiet n' w := by
  intro x y a b
  apply vanish B' (Residue.left w y) _ x a
  intro i u z l
  exact vanish B' (Residue.right w (B'.atom i z)) (fun j t v h => e i u j t z v l h) y b

end Truncation
end Interval
end IU1636.Relative
