import AdicWordAssignment1636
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
namespace AdicWord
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
open Adic (Data Completion Coherent SequenceD)
variable {F : Factorial V} {R : Presentation V D.carrier}
variable {L : Completion F P₁} {d : Data P₁} {a b c : Point L.H}
open Resolution (Integers)
open Heisenberg (powers_measurable Twist null col both)
open Rational (span span_group)
open Summands (compose)
variable {Z' : Integers V} {L' : Rational.Line V} {W : Sparse.Sum Z'.G I}
variable {P : Presentation V I} {Q : Presentation V Z'.G.carrier}
  {N : Presentation V W.H.carrier}

theorem aggregate (B : Sparse.Sum H I)
    {Q : Presentation V H.carrier} {N : Presentation V B.H.carrier}
    (b : Layout P Q H.id N) (g : Abelian G) (l : Law P₁)
    {φ : V.obj → Point H → Point G} (d : Coefficients φ) (p : Preserves I φ)
    (e : ∀ {Z A} {β : V.obj → V.obj} {x : V.obj → Point H}, Family V Z A →
      P.Plot Z A β → Sample Q Z A x → Sample P₁ Z A (fun t => φ (β t) (x t))) :
    ∃ t : Arrow B.H G, Regular N P₁ t.val ∧ ∀ i, V.mem i I → ∀ y, t.val (B.atom i y) = φ i y := by
  obtain ⟨C⟩ := direct_sum g I
  obtain ⟨o⟩ := Fold.operator C g
  obtain ⟨_,s⟩ := layout P P₁ G.unit_mem C.carrier
  refine ⟨Fold.lift B o d p,?_,?_⟩
  · intro Z A x a h
    exact Fold.evaluate o (Φ:=fun _ => φ) a b s l h (fun _ i k => d i k) (fun _ _ => p)
      (fun i k => e a i k)
  intro i h y
  simp only [Fold.lift,Fold.atom _ _ d p h]

theorem evaluate (Z : Integers V) (B : Sparse.Sum Z.G I)
    {Q : Presentation V Z.G.carrier} {N : Presentation V B.H.carrier}
    (b : Layout P Q Z.G.id N) (s : Assignment P P₁) (g : Abelian G) (l : Law P₁) :
    ∃ t : Arrow B.H G, Regular N P₁ t.val ∧ ∀ i, V.mem i I → t.val (B.atom i Z.gen) = s.val i := by
  obtain ⟨φ,d,p,e,j⟩ := coefficient Z Q s g l
  obtain ⟨t,w,h⟩ := aggregate B b g l d p j
  exact ⟨t,fun a b => w a b,fun i a => (h _ a _).trans (e i)⟩

end AdicWord
end Interval
end IU1636.Relative
