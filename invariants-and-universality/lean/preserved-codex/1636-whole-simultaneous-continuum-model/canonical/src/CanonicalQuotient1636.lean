import CanonicalHosts1636
import CanonicalCode1636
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

/-- Form the single simultaneous statement at the specified quotient.
In particular all of the abstract and measurable structures have the
same sets, ordinals, powers and membership as the decoder and ladder set. -/
theorem on_model {θ Δ : V.obj} (t : ScaleAt V θ) (a : Adec V) (y : Displays V)
    (g : Guesses V Δ) (l : ClubGuess V Δ) : Combined V.toSets := by
  have prior : Discrete.Combined V.toSets :=
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨θ,t⟩,tables a,ladders l,y⟩,BorelHosts.binary_face y⟩,Language.negative g t⟩,
      Expansion.negative g t⟩,Nil.positive a⟩,Alternation.GroupCase.negative g t,
      Alternation.LieCase.negative g t⟩,Labelled.positiveAssoc a t.1,Labelled.positiveLie a t.1⟩,
      Discrete.additive V,Discrete.cycles V⟩
  have profiles : Profiles.Combined V.toSets := ⟨prior,Profiles.groups t a,Profiles.rings t a⟩
  have charts : Charts.Combined V.toSets := ⟨profiles,Charts.palettes y⟩
  have bounded : Summands.Combined V.toSets := ⟨charts,Summands.hosts y⟩
  have c := t.2.1
  have groups : Heisenberg.Combined V.toSets := ⟨bounded,Heisenberg.hosts c y⟩
  have unrestricted : Guest.Combined V.toSets := ⟨groups,Guest.hosts c y⟩
  have skew : Skew.Combined V.toSets := ⟨unrestricted,Skew.hosts c y⟩
  have self : Closure.Combined V.toSets := ⟨skew,Closure.table y⟩
  exact ⟨⟨self,Operation.cycles c y⟩,hosts c y⟩

end Canonical
end Interval
end IU1636.Relative
