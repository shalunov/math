import ResolutionSides1636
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
namespace Resolution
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
open TorsionPairs (Tor tor)
variable {B' : Sparse.Sum G I} {p' : Presentation V D.carrier} {i₁ i₂ i₃ : V.N}
open TorsionPairs (All)
open Rational (Clear through div_sum proj powers kernel equalizer)
variable {B₁ : Sparse.Sum C.G I} {T₁ : Circle V} {B₂ : Sparse.Sum T₁.G I}
open Rational (Dual)
open BorelFunctions (idArrow)
variable {R₁ : Rational.Line V}
variable {R : Cover V} {x₁ y₁ z₁ : Point R.F} {x₂ y₂ z₂ : Point R.K}
variable {Y' : Dual R.K G} {w : Bilinear G G D}
variable {c : Choice R G} {P₄ : Presentation V Y'.H.carrier}
  {P₅ : Presentation V R.F.carrier} {P₆ : Presentation V R.K.carrier}

open BorelFunctions (Indexed Roots)

theorem matrix (c : Choice R G) (g : Abelian G) (l : Law P₁) (b : Y'.eval.Borel P₄ P₆ P₁)
    (u : w.Borel P₁ P₁ p') (d : Abelian D) (s : Law p') (v : Roots p')
    (P₅ : Presentation V R.F.carrier) :
    ∃ m : Matrix Y'.H.carrier Y'.H.carrier R.F R.F D,
      m.Borel P₄ P₄ P₅ P₅ p' ∧ ∀ i j : Point Y'.H,
      (∀ k x, m.val i.v j.v (R.r.val k) x = c.val Y' w j (Y'.eval.val i k) x) ∧
      ∀ x k, m.val i.v j.v x (R.r.val k) =
        c.val Y' (Rational.flip w) i (Y'.eval.val j k) x := by
  obtain ⟨m,h,a⟩ := BorelFunctions.extend_joint R.swap R.clear R.L.swap R.L.clear
    R.q R.r d s v R.small P₅ (c.firstSide g l b u) (c.lastSide g l b u)
    (fun i _ => c.sides g l b u i)
  let M : Matrix Y'.H.carrier Y'.H.carrier R.F R.F D :=
    ⟨fun i j => m.val (V.ordered i j),fun i j x y => m.df (i.ordered j) x y,
      fun _ i _ j => m.left _ (pair_mem i j),fun _ i _ j => m.right _ (pair_mem i j)⟩
  refine ⟨M,fun r i j => a r (Charts.ordered _ _ r i j),?_⟩
  intro i j
  have k := h _ (pair_mem i.mem j.mem)
  simpa only [Choice.firstSide,Choice.lastSide,Heisenberg.left,Heisenberg.right,
    π₀_pair,π₁_pair,Point.read_v,M] using k
end Resolution
end Interval
end IU1636.Relative
