import TruncationTest1636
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
variable {F' : Sparse.Sum D I} {O' : Fold.Operator F'}

structure Forms (G D : GroupCode V) where
  val : V.N → Bilinear G G D
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {i : 𝒳 → V.N} {x y : 𝒳 → Point G},
    DN 𝒞 i → DG 𝒞 x → DG 𝒞 y → DG 𝒞 (fun t => (val (i t)).val (x t) (y t))
  quiet : ∀ n, Quiet n (val n)

variable (M' : Matrix I I G G D) (B' : Sparse.Sum G I) (O' : Fold.Operator F')
theorem lineD {n : 𝒳 → V.N} {a : 𝒳 → V.obj} {x : 𝒳 → Point G} {y : 𝒳 → Point B'.H}
    (r : DN 𝒞 n) (i : DF 𝒞 a) (b : DG 𝒞 x) (c : DG 𝒞 y) :
    DG 𝒞 (fun t => (matrix M' (n t)).line B' O' (a t) (x t) (y t)) :=
  O'.df (routeD B' F' (Φ:=fun z => (matrix M' (n z)).along (a z) (x z))
    (fun _ => Matrix.alongD _ _ _) c
    (fun j v => clipD M' r.up.up i.up.up j b.up.up v))

def forms : Forms B'.H D where
  val n := (matrix M' n).tensor B' B' O' O'
  df := by
    intro _ _ n _ y i p q
    exact O'.df (routeD B' F' (Φ:=fun z => (matrix M' (n z)).column B' O' (y z))
      (fun _ => Matrix.columnD _ _ _ _) p
      (fun j x => lineD _ _ _ i.up.up j x q.up.up))
  quiet := by
    intro n
    apply quiet_atoms B'
    intro i a j b x y p q
    rw [Matrix.entry _ _ _ _ _ a b]
    exact vanish_clip M' n i j x y p q

theorem measurable {Q : Presentation V B'.H.carrier} {S : Presentation V F'.H.carrier}
    (b : Layout P₀ P₁ G.id Q) (s : Layout P₀ P₄ D.id S) (l : Law P₄)
    (m : M'.Borel P₀ P₀ P₁ P₁ P₄) (u : V.AtMost G.carrier V.omega) (n : V.N) :
    ((forms M' B' O').val n).Borel Q Q P₄ :=
  Matrix.borel _ _ _ _ _ b b s s l (borel m u n)

end Truncation
end Interval
end IU1636.Relative
