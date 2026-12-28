import TorsionPairsChoices1636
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
namespace TorsionPairs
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
open Truncation (Forms Quiet)
variable {Y' : GroupCode V} {C₁ : Cube Y' V.omega} {P₄ : Presentation V D.carrier}
  {Q₁ : Presentation V Y'.carrier} {D₁ : Factorial V} {F₁ : Forms Y' D}
open Residue (read readD)
variable {c : V.obj} {D₂ : Factorial V} {s : V.obj}

def Invariant (G H D : GroupCode V) (n : V.N) (f : V.obj) :=
  (∀ x y : Point G, ∀ z : Point H, eval D f (x*y) z = eval D f x z * eval D f y z) ∧
  (∀ x : Point G, ∀ y z : Point H, eval D f x (y*z) = eval D f x y * eval D f x z) ∧
  ∀ x : Point G, ∀ y : Point H, power x n = 1 → power y n = 1 → eval D f x y = 1

theorem invariantD (G H D : GroupCode V)
    {i : 𝒳 → V.N} {f : 𝒳 → V.obj} (e : DN 𝒞 i) (a : DF 𝒞 f) :
    DP 𝒞 (fun t => Invariant G H D (i t) (f t)) := by
  unfold Invariant
  refine DP.both ?_ (DP.both ?_ ?_)
  · apply IU16410.DP.allG
    apply IU16410.DP.allG
    apply IU16410.DP.allG
    apply IU16410.DP.eqG <;>
      repeat' first | apply evalD a.up.up.up | apply DG.mul | apply DG.read
                    | apply DF.here2 | apply DF.here1 | apply DF.here
  · apply IU16410.DP.allG
    apply IU16410.DP.allG
    apply IU16410.DP.allG
    apply IU16410.DP.eqG <;>
      repeat' first | apply evalD a.up.up.up | apply DG.mul | apply DG.read
                    | apply DF.here2 | apply DF.here1 | apply DF.here
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  apply DP.imp (IU16410.DP.eqG (internal_power (DG.read DF.here1) e.up.up) (DG.const _ _))
  apply DP.imp (IU16410.DP.eqG (internal_power (DG.read (DF.here _)) e.up.up) (DG.const _ _))
  exact IU16410.DP.eqG (evalD a.up.up (DG.read DF.here1) (DG.read (DF.here _))) (DG.const _ _)

def remove (L : Factorial V) (p : Forms Y' D) (c : V.obj) (n : V.N) (f : V.obj)
    (x : Point G) (y : Point H) :=
  eval D f x y * ((p.val (L.val n)).val (Residue.read Y' (π₀ V (take V c n f)) x)
    (Residue.read Y' (π₁ V (take V c n f)) y))⁻¹

theorem update (d : Abelian D) (h : Invariant G H D (D₁.val n') f)
    (b : Valid G H D₁ F₁ n' f (take V c n' f))
    (u : ∀ x : Point G, ∀ y : Point H, eval D g x y = remove D₁ F₁ c n' f x y) :
    Invariant G H D (D₁.val n'.next) g := by
  let _ : CommGroup (Point D) := { (inferInstance : _root_.Group (Point D)) with mul_comm := d }
  refine ⟨?_,?_,?_⟩
  · intro x y z
    simp only [u,remove,h.1,b.1 x y,(F₁.val (D₁.val n')).left,mul_inv_rev]
    ac_rfl
  · intro x y z
    simp only [u,remove,h.2.1,b.2.1 y z,(F₁.val (D₁.val n')).right,mul_inv_rev]
    ac_rfl
  intro x y a k
  rw [u,remove,b.2.2 x y a k,mul_inv_cancel]
end TorsionPairs
end Interval
end IU1636.Relative
