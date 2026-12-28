import CanonicalPrinted1636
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
namespace Canonical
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
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}
open Values (Output Engine)
open Heisenberg (Kills)
open Discrete (StandardAbelian AbelianOn)
variable {L : Rational.Line V} {E : Circle V} {O : Output V}
variable {D : GroupCode V} {R : Presentation V D.carrier}
variable {Y₀ L₀ K₀ N O₀ Λ J₀ g h v b c : V.obj}
open Discrete (Total Bundle Placed Accepts)
open Operation (AddAt)
open Summands (Into)
open Values (Linear)
open Signs (Alternating)
variable {S₁ T₁ N₁ W₁ F₁ B₁ J₁ Θ Z₀ X₀ X₁ Y₁ F₀ : V.obj}
variable {r₁ : Realization (G:=G) P₁} {r₂ : Realization (G:=D) R}
variable {φ : Point C.H → Point D}
open FiniteForm (Axis Word Form Aligned)
variable {J₂ : Engine O} {A₂ : Cube J₂.C.H V.omega}
variable {r₀ : Realization (G:=O.group) O.P} {r₃ : Realization (G:=J₂.C.H) J₂.space}

/-- The entire interpretation, including the auxiliary stronger hosts. -/
theorem simultaneous (h : Syntax.Con Syntax.ordinary) :
    Syntax.Con (Syntax.withSentence sentence.test) := by
  obtain ⟨M,_,a⟩ := realized (full_stages h)
  exact (Syntax.con_sentence sentence).mpr ⟨M,a⟩

/-- Concrete simultaneous realization in a single countable ordinary model.
The retained orders, names and quotient maps are exposed by full_stages. -/
theorem interpreted (h : Syntax.Con Syntax.ordinary) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ Printed M.toSets := by
  obtain ⟨M,n,a⟩ := realized (full_stages h)
  exact ⟨M,n,printed a⟩

/-- §16.3.6, uni:model. One sentence, with all clauses evaluated together. -/
theorem uni_model (h : Syntax.Con Syntax.ordinary) :
    Syntax.Con (Syntax.withSentence uniModel.test) := by
  obtain ⟨M,_,a⟩ := interpreted h
  exact (Syntax.con_sentence uniModel).mpr ⟨M,a⟩

end Canonical
end Interval
end IU1636.Relative
