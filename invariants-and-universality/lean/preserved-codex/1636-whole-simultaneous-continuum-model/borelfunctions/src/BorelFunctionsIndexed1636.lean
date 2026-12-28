import BorelFunctionsCross1636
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
namespace BorelFunctions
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
variable {C₂ : Cube D X} {t' : Point C₂.H}
variable {S₁ : Space P' p'}

structure Indexed (P : Presentation V X) (R : Presentation V D.carrier)
    (G H : GroupCode V) where
  val : V.obj → Point G → Point H → Point D
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {i : 𝒳 → V.obj} {x : 𝒳 → Point G} {y : 𝒳 → Point H},
    DF 𝒞 i → DG 𝒞 x → DG 𝒞 y → DG 𝒞 (fun z => val (i z) (x z) (y z))
  borel : ∀ x y, Borel P R (fun t => val t x y)
  left : ∀ i, V.mem i X → ∀ x y z, val i (x*y) z = val i x z * val i y z
  right : ∀ i, V.mem i X → ∀ x y z, val i x (y*z) = val i x y * val i x z

namespace Indexed
variable (w : Indexed P' p' G H) (S : Space P' p')

theorem internal (x : Point G) (y : Point H) :
    InternalFn V (fun t => (w.val t x y).v) :=
  fun t => (w.df t (DG.const _ _) (DG.const _ _)).val

theorem value (a : V.mem i X) (x y) :
    S.val (S.put (fun t => w.val t x y)) i = w.val i x y :=
  S.at_put (w.internal _ _) (w.borel _ _) a

def bundle : Bilinear G H S.H where
  val x y := S.put (fun t => w.val t x y)
  df := by
    intro _ _ x y b c
    exact S.putD (φ:=fun z t => w.val t (x z) (y z)) (fun _ => w.internal _ _)
      (w.df (DF.here _) b.up.up c.up.up)
  left := by
    intro x y z
    apply S.ext
    intro i a
    rw [S.times a,w.value S a,w.value S a,w.value S a,w.left i a]
  right := by
    intro x y z
    apply S.ext
    intro i a
    rw [S.times a,w.value S a,w.value S a,w.value S a,w.right i a]

def read (b : Bilinear G H S.H) : Indexed P' p' G H where
  val i x y := S.val (b.val x y) i
  df i x y := S.df (b.df x y) i
  borel x y := S.borel _
  left i a x y z := by rw [b.left,S.times a]
  right i a x y z := by rw [b.right,S.times a]

theorem extend (g : Abelian G) (c : Clear G) (a : Abelian T') (e : Clear T')
    (q : Cosets.Quot K' T') (r : Restriction K' H) (d : Abelian D) (l : Law p') (v : Roots p')
    (z : Indexed P' p' H G) (agree : ∀ i, V.mem i X →
      ∀ x y, z.val i x (r.val y) = w.val i (r.val x) y) :
    ∃ u : Indexed P' p' G G, ∀ i, V.mem i X →
      (∀ x y, u.val i (r.val x) y = z.val i x y) ∧ ∀ x y, u.val i x (r.val y) = w.val i x y := by
  obtain ⟨F⟩ := space P' d l
  obtain ⟨b,k,t⟩ := cross_extend g c a e q r F.swap (F.divisible v) (z.bundle F) (w.bundle F)
    (fun x y => F.ext fun i j => (z.value F j x _).trans
      ((agree i j x y).trans (w.value F j _ y).symm))
  refine ⟨read F b,fun i j => ⟨?_,?_⟩⟩
  · intro x y
    change F.val (b.val _ _) i = _
    rw [k]
    exact z.value F j _ _
  intro x y
  change F.val (b.val _ _) i = _
  rw [t]
  exact w.value F j _ _
end Indexed
end BorelFunctions
end Interval
end IU1636.Relative
