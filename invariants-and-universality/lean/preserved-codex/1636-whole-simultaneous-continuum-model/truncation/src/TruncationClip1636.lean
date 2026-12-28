import TruncationVanishing1636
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

def Safe (m : Matrix I I G G D) (n : V.N) (i j : V.obj) :=
  ∀ x y, power x n = 1 → power y n = 1 → m.val i j x y = 1

variable (M' : Matrix I I G G D)

theorem safeD {n : 𝒳 → V.N} {i j : 𝒳 → V.obj} (r : DN 𝒞 n) (a : DF 𝒞 i) (b : DF 𝒞 j) :
    DP 𝒞 (fun t => Safe M' (n t) (i t) (j t)) := by
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  apply DP.imp (IU16410.DP.eqG (internal_power (DG.read DF.here1) r.up.up) (DG.const _ _))
  apply DP.imp (IU16410.DP.eqG (internal_power (DG.read (DF.here _)) r.up.up) (DG.const _ _))
  exact IU16410.DP.eqG (M'.df a.up.up b.up.up (DG.read DF.here1) (DG.read (DF.here _))) (DG.const _ _)

def clip (n : V.N) (i j : V.obj) (x y : Point G) :=
  if Safe M' n i j then M'.val i j x y else 1

theorem clipD {n : 𝒳 → V.N} {i j : 𝒳 → V.obj} {x y : 𝒳 → Point G}
    (r : DN 𝒞 n) (a : DF 𝒞 i) (b : DF 𝒞 j) (u : DG 𝒞 x) (v : DG 𝒞 y) :
    DG 𝒞 (fun t => clip M' (n t) (i t) (j t) (x t) (y t)) := by
  change DF 𝒞 (fun t => (clip M' (n t) (i t) (j t) (x t) (y t)).v)
  simp only [clip,apply_ite Point.v]
  exact branch (safeD _ r.up a.up b.up) (M'.df a b u v).val (DF.const _ _)

def matrix (n : V.N) : Matrix I I G G D where
  val := clip M' n
  df := fun a b u v => clipD _ (DN.const _ _) a b u v
  left := by
    intro i a j b x y z
    unfold clip
    split
    · exact M'.left i a j b x y z
    exact (one_mul _).symm
  right := by
    intro i a j b x y z
    unfold clip
    split
    · exact M'.right i a j b x y z
    exact (one_mul _).symm

theorem vanish_clip (n : V.N) (i j) (x y) (a : power x n = 1) (b : power y n = 1) :
    (matrix M' n).val i j x y = 1 := by
  change clip _ _ _ _ _ _ = _
  unfold clip
  split
  · next h => exact h _ _ a b
  rfl

end Truncation
end Interval
end IU1636.Relative
