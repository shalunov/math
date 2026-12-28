import IntegralFormsAssembly1636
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
namespace IntegralForms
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
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
open Stitch (Late)
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}

/-- Alternation for arbitrary small abelian groups. The limiting homomorphism
is internal algebraic data used to form the guest table, with no measurability
claim about that table. -/
theorem alternation (a : Abelian G) (d : Abelian D) (v : Divisible D)
    (z : V.AtMost G.carrier V.omegaTwo) (b : Bilinear G G D) (e : ∀ x, b.val x x = 1) :
    ∃ w : Bilinear G G D, ∀ x y, w.val x y * (w.val y x)⁻¹ = b.val x y := by
  obtain ⟨U,J,s⟩ := cyclic_exhaustion a
  obtain ⟨f,h⟩ := family a d s z b e
  obtain ⟨C⟩ := Exponents.cube d V.omega
  obtain ⟨q,r⟩ := average C d v
  refine ⟨⟨fun x y => q.val (seq C f x y),fun x y => q.df (seqD C f x y),?_,?_⟩,?_⟩
  · intro x y z
    rw [←q.times]
    apply IntegralForms.equal C q r
    apply Late.mono ((covers s x).both ((covers s y).both (covers s z)))
    intro n t
    rw [C.times n.nat,at_seq,at_seq,at_seq]
    exact ((h n).2 _ _ _ t.1 t.2.1 t.2.2).1
  · intro x y z
    rw [←q.times]
    apply IntegralForms.equal C q r
    apply Late.mono ((covers s x).both ((covers s y).both (covers s z)))
    intro n t
    rw [C.times n.nat,at_seq,at_seq,at_seq]
    exact ((h n).2 _ _ _ t.1 t.2.1 t.2.2).2
  intro x y
  change q.val _ * (q.val _)⁻¹ = _
  rw [←q.inverse,←q.times]
  apply r
  apply Late.mono ((covers s x).both (covers s y))
  intro n t
  rw [C.times n.nat,C.inverse n.nat,at_seq,at_seq]
  exact (h n).1 _ _ t.1 t.2

end IntegralForms
end Interval
end IU1636.Relative
