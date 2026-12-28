import CanonicalStages1636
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

open IU1634.Syntax

/-- The five laws and the five internal positive assertions of uni:varieties. -/
def InternalHosts (M : Sets.{0}) :=
  Stitch.PositiveGroup M ∧ Labelled.PositiveLie M ∧ Stitch.PositiveRing M ∧
  Labelled.PositiveAssoc M ∧ Nil.Positive M

/-- The standard Borel coexistence clauses. The guest bound is the
continuum, so the very same hosts serve all smaller bounds. -/
def StandardHosts (M : Sets.{0}) :=
  BorelHosts.BinaryFace M ∧ Hosts M ∧ IntegralForms.GroupHost M ∧ Heisenberg.Hosts M ∧
  Operation.Cycles M

/-- The associative assertion includes rings (empty scalar set) and
algebras. Each minimum quantifies over covers by the ambient reduct. -/
def ExternalMinima (M : Sets.{0}) :=
  Alternation.GroupCase.Negative M ∧ Alternation.LieCase.Negative M ∧
  Expansion.NegativeAssoc M ∧ Language.Negative M

/-- Boundary-of-Universality, uni:model, lines 3391–3399. -/
def Printed (M : Sets.{0}) :=
  Core M ∧ InternalHosts M ∧ StandardHosts M ∧ ExternalMinima M

def internalCode : Code (fun M _ => InternalHosts M) :=
  Stitch.groupCode.both (Labelled.codeLie.both (Stitch.ringCode.both
    (Labelled.codeAssoc.both Nil.positiveCode)))

def standardCode : Code (fun M _ => StandardHosts M) :=
  BorelHosts.binaryCode.both (code.both (Guest.groupCode.both
    (Heisenberg.code.both Operation.code)))

def externalCode : Code (fun M _ => ExternalMinima M) :=
  Alternation.groupCode.both (Alternation.lieCode.both
    (Expansion.negativeCode.both Language.negativeCode))

def uniModel : Code (fun M _ => Printed M) :=
  coreCode.both (internalCode.both (standardCode.both externalCode))

theorem printed {M : Sets.{0}} (a : Combined M) : Printed M := by
  obtain ⟨b,tensor⟩ := a
  obtain ⟨b,cycles⟩ := b
  obtain ⟨b,_⟩ := b
  obtain ⟨b,_⟩ := b
  obtain ⟨b,_,group⟩ := b
  obtain ⟨b,bounded⟩ := b
  obtain ⟨b,_⟩ := b
  obtain ⟨b,_⟩ := b
  obtain ⟨b,pg,pr⟩ := b
  obtain ⟨b,_,_⟩ := b
  obtain ⟨b,pa,pl⟩ := b
  obtain ⟨b,ng,nl⟩ := b
  obtain ⟨b,ps⟩ := b
  obtain ⟨b,na⟩ := b
  obtain ⟨⟨core,binary⟩,ns⟩ := b
  exact ⟨core,⟨pg,pl,pr,pa,ps⟩,⟨binary,tensor,group,bounded,cycles⟩,ng,nl,na,ns⟩

end Canonical
end Interval
end IU1636.Relative
