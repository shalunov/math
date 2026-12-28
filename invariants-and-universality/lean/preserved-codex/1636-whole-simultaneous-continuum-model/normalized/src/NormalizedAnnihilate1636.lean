import NormalizedSquare1636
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
namespace Normalized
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
open Resolution (Choice)
variable {R : Resolution.Cover V} {x₁ y₁ z₁ : Point R.F} {x₂ y₂ z₂ : Point R.K}
variable {Y' : Dual R.K G} {w : Bilinear G G D}
variable {c : Choice R G} {P₄ : Presentation V Y'.H.carrier}
  {P₅ : Presentation V R.F.carrier} {P₆ : Presentation V R.K.carrier}
variable {q' : Cosets.Quot K' H} {f' : Arrow G H}
variable {N' : Sparse.Sum H I} {QI : Presentation V I}
  {PB : Presentation V B'.H.carrier} {PN : Presentation V N'.H.carrier}
variable {f : Point G → Point H}
variable {B : Sparse.Sum R.F I} {N : Sparse.Sum R.K I}
  {PB' : Presentation V B.H.carrier} {PN' : Presentation V N.H.carrier}
variable {B₂' : Sparse.Sum R.F Y'.H.carrier} {N₂' : Sparse.Sum R.K Y'.H.carrier}
  {PB₂ : Presentation V B₂'.H.carrier} {PN₂ : Presentation V N₂'.H.carrier}
variable {A' : Twist (null G H)} {PA : Presentation V A'.H.carrier}
variable {T : Twist (null G B₂'.H)} {PT : Presentation V T.H.carrier}
variable {t : Bilinear B₂'.H B₂'.H D} {u : Bilinear G B₂'.H D} {e : Arrow N₂'.H G}
variable {z : Bilinear G B₂'.H D}

theorem kill (g : Abelian G) (d : Abelian D)
    (b : Glued w Y' (B:=B₂') (N:=N₂') e u t)
    (a : Glued (Rational.flip w) Y' (B:=B₂') (N:=N₂') e z (Rational.flip t))
    (T : Twist (null G B₂'.H)) :
    ∀ x, (graph (B:=B₂') (N:=N₂') T g e).image (whole N₂'.H) x →
      ∀ y, (square T w u z t d).val x y = 1 ∧ (square T w u z t d).val y x = 1 := by
  rintro _ ⟨k,_,rfl⟩ y
  obtain ⟨s,h,rfl⟩ := T.decompose y
  have i (x : Point G) : z.val x ((inc B₂' N₂').val k) = w.val (e.val k) x := a.1 _ _
  have j (x : Point B₂'.H) : t.val x ((inc B₂' N₂').val k) = z.val (e.val k) x := a.2 _ _
  have m (v : Bilinear G B₂'.H D) : v.val (e.val k)⁻¹ h = (v.val (e.val k) h)⁻¹ :=
    (Residue.left v h).inverse _
  have n : w.val s (e.val k)⁻¹ = (w.val s (e.val k))⁻¹ := (Residue.right w s).inverse _
  simp only [graph,both,negMap,square_eq,Heisenberg.inverse,b.1,b.2,i,j,m,n,
    inv_mul_cancel,one_mul,and_true]
  rw [←mul_assoc,d (w.val _ _)⁻¹, mul_assoc _ _ (w.val _ _), inv_mul_cancel, mul_one, inv_mul_cancel]

end Normalized
end Interval
end IU1636.Relative
