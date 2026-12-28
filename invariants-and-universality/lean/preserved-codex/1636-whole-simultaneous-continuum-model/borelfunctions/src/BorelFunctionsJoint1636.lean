import BorelFunctionsIndexed1636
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

theorem Indexed.joint (w : Indexed P' p' G H) (g : V.AtMost G.carrier V.omega)
    (h : V.AtMost H.carrier V.omega) (a : Family V Z A)
    {x : V.obj → Point G} {y : V.obj → Point H}
    (b : P'.Plot Z A α) (m : Sample P₁ Z A x) (n : Sample P₂ Z A y) :
    Sample p' Z A (fun z => w.val (α z) (x z) (y z)) := by
  let φ (p t : V.obj) := (w.val (α t) (Heisenberg.left G p) (Heisenberg.right H p)).v
  have u := Palette.switch (δ:=φ) (Q':=p') a
    (product_low (cross_spec V _ _) (omegaInf V) g h) (Charts.ordered _ _ a m n)
    (fun i t => (w.df (b.1 t) (leftD i) (rightD i)).val)
    (fun _ _ => w.borel _ _ a b)
  simpa only [Sample,φ,Heisenberg.left,Heisenberg.right,π₀_pair,π₁_pair,Point.read_v] using u

theorem extend_joint (g : Abelian G) (c : Clear G) (a : Abelian T') (e : Clear T')
    (q : Cosets.Quot K' T') (r : Restriction K' H) (d : Abelian D) (l : Law p') (v : Roots p')
    (m : V.AtMost G.carrier V.omega) (P : Presentation V G.carrier)
    (z : Indexed P' p' H G) (w : Indexed P' p' G H) (agree : ∀ i, V.mem i X →
      ∀ x y, z.val i x (r.val y) = w.val i (r.val x) y) :
    ∃ u : Indexed P' p' G G,
      (∀ i, V.mem i X → (∀ x y, u.val i (r.val x) y = z.val i x y) ∧
        ∀ x y, u.val i x (r.val y) = w.val i x y) ∧
      ∀ {Z A} {α : V.obj → V.obj} {x y : V.obj → Point G}, Family V Z A →
        P'.Plot Z A α → Sample P Z A x → Sample P Z A y →
          Sample p' Z A (fun t => u.val (α t) (x t) (y t)) := by
  obtain ⟨u,b⟩ := w.extend g c a e q r d l v z agree
  exact ⟨u,b,fun a h i j => u.joint m m a h i j⟩
end BorelFunctions
end Interval
end IU1636.Relative
