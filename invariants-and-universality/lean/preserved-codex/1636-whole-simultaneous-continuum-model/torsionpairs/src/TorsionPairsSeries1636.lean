import TorsionPairsLabels1636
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
open Stitch (Late)
variable {y₁ y₂ : Point C₁.H}

structure Series (L : Factorial V) (p : Forms Y' D) (C₁ : Cube Y' V.omega) where
  val : V.N → Point C₁.H → Point C₁.H → Point D
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {n : 𝒳 → V.N} {x y : 𝒳 → Point C₁.H},
    DN 𝒞 n → DG 𝒞 x → DG 𝒞 y → DG 𝒞 (fun z => val (n z) (x z) (y z))
  start : ∀ x y, val 0 x y = 1
  step : ∀ n x y, val n.next x y = val n x y *
    (p.val (L.val n)).val (C₁.get x n.val) (C₁.get y n.val)

theorem series (L : Factorial V) (p : Forms Y' D) (C₁ : Cube Y' V.omega) :
    Nonempty (Series L p C₁) := by
  obtain ⟨X,r⟩ := V.map_space (cross V C₁.H.carrier C₁.H.carrier) D.carrier
  obtain ⟨f,u,t⟩ := write (u:=fun (_ _ : Point C₁.H) => (1 : Point D)) (fun _ _ => DG.const _ _) r
  obtain ⟨s,_,o,z⟩ := iterate (T:=fun n j (x y : Point C₁.H) => eval D j x y *
      (p.val (L.val n)).val (C₁.get x n.val) (C₁.get y n.val))
    (fun i e x y => (evalD e x y).mul (p.df (L.df i) (C₁.df x i) (C₁.df y i))) r u
  refine ⟨fun n => eval D (G:=C₁.H) (H:=C₁.H) (V.ev s n.val),
    fun i x y => evalD ((DF.const _ _).ev i) x y,?_,z⟩
  change ∀ x y : Point C₁.H, eval D (V.ev s V.empty) x y = 1
  rw [o]
  exact t

namespace Series
variable (S₁ : Series D₁ F₁ C₁)

theorem left (d : Abelian D) (n : V.N) (x y z : Point C₁.H) :
    S₁.val n (x*y) z = S₁.val n x z * S₁.val n y z := by
  let _ : CommGroup (Point D) := { (inferInstance : _root_.Group (Point D)) with mul_comm := d }
  refine N.ind (P:=fun i => S₁.val i (x*y) z = S₁.val i x z * S₁.val i y z) ?_
    (by simp only [S₁.start,one_mul]) ?_ n
  · apply IU16410.DP.eqG <;>
      repeat' first | apply S₁.df (DN.read (DF.input _)) (DG.const _ _) (DG.const _ _) | apply DG.mul
  intro i e
  rw [S₁.step,S₁.step,S₁.step,e,C₁.times i.nat,(F₁.val _).left]
  ac_rfl

theorem right (d : Abelian D) (n : V.N) (x y z : Point C₁.H) :
    S₁.val n x (y*z) = S₁.val n x y * S₁.val n x z := by
  let _ : CommGroup (Point D) := { (inferInstance : _root_.Group (Point D)) with mul_comm := d }
  refine N.ind (P:=fun i => S₁.val i x (y*z) = S₁.val i x y * S₁.val i x z) ?_
    (by simp only [S₁.start,one_mul]) ?_ n
  · apply IU16410.DP.eqG <;>
      repeat' first | apply S₁.df (DN.read (DF.input _)) (DG.const _ _) (DG.const _ _) | apply DG.mul
  intro i e
  rw [S₁.step,S₁.step,S₁.step,e,C₁.times i.nat,(F₁.val _).right]
  ac_rfl
end Series
end TorsionPairs
end Interval
end IU1636.Relative
