import AdicSparse1636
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
namespace Adic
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
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Envelope (Cong congD)
open Normalized (Regular Internal)
variable {F : Factorial V} {B : Sparse.Sum G I} {P : Presentation V I}
  {Q : Presentation V B.H.carrier} {C : Cube G V.omega} {W : Presentation V C.H.carrier}

structure Data (P : Presentation V G.carrier) where
  abelian : Abelian G
  law : Law P
  roots : Roots G
  root_plot : ∀ n, Regular P P (roots.get n)
  selector : Selector G
  cut_plot : ∀ n, Regular P P (selector.cut n)

theorem sparse_data (g : Abelian G) (c : V.AtMost G.carrier V.omega)
    (l : Layout P P₁ G.id Q) : Nonempty (Data (G:=B.H) Q) := by
  obtain ⟨s⟩ := selectors g
  obtain ⟨R⟩ := roots G
  refine ⟨⟨B.abelian,l.law B (Palette.law c _),liftedRoot B R,?_,lifted B R s,?_⟩⟩
  · intro n
    have d : Internal (R.get n) := fun t => R.df (DN.const _ _) t
    intro Z A x a b; exact Normalized.route_plot (B':=B) (N':=B) l l d (R.one n) (Normalized.discrete c d) a b
  intro n
  have d : Internal (s.cut n) := fun t => s.df (DN.const _ _) t
  intro Z A x a b; exact Normalized.route_plot (B':=B) (N':=B) l l d (s.one n) (Normalized.discrete c d) a b

theorem sparse_chart (B : Sparse.Sum G I) (P : Presentation V I)
    (g : Abelian G) (c : V.AtMost G.carrier V.omega) :
    ∃ Q : Presentation V B.H.carrier, Nonempty (Data (G:=B.H) Q) := by
  obtain ⟨R⟩ := Palette.present c G.unit_mem
  obtain ⟨Q,l⟩ := layout P R G.unit_mem B.carrier
  exact ⟨Q,sparse_data (B:=B) g c l⟩

end Adic
end Interval
end IU1636.Relative
