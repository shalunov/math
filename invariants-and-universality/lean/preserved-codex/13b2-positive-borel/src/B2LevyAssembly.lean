import B2OfferChallenge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
variable {gs : Set V.obj} {z : Generic (levyOrder V δ) gs}

open IU13B1.Large
variable {tasks : Set (copyRequest V)}

def levyAssemblies (V : ZFCModel.{0}) {δ : V.obj} {gs : Set V.obj}
    (z : Generic (levyOrder V δ) gs) (H : V.obj)
    (F : (extension (levyPresentation V δ) z).obj)
    (tasks : Set (copyRequest V)) (R : V.obj) :=
  let e := checkInclusion (levyPresentation V δ) z
  let E := extension (levyPresentation V δ) z
  ∃ γ T U, V.Ordinal γ ∧
    exactProjections V E R γ T U (e.j γ) (e.j T) (e.j U) ∧
    ∀ d d', dropped V d → dropped E d' →
      pairedArenas V E tasks d γ T U (e.j (V.app H δ)) F d' (e.j γ) (e.j T) (e.j U)

theorem levyAssemblies.win {F : (extension (levyPresentation V δ) z).obj}
    (h : levyAssemblies V z H F tasks R) (b : branchAnswers V tasks)
    (m : moveAlphabet (extension (levyPresentation V δ) z)
      ((checkInclusion (levyPresentation V δ) z).j (V.app H δ)) F) : won V R := by
  obtain ⟨γ,T,U,_,p,g⟩ := h
  obtain ⟨d,a,t⟩ := dropBit_exists V
  obtain ⟨d',a',t'⟩ := dropBit_exists (extension (levyPresentation V δ) z)
  exact (g d d' ⟨a,t⟩ ⟨a',t'⟩).decide p b m ⟨a,t⟩ ⟨a',t'⟩

/-- One collapse and one choice order for the entire family of payoffs. -/
structure actualAlphabet (V : ZFCModel.{0}) (δ : V.obj) where
  H : V.obj
  ρ : V.obj
  levelsOk : levels V δ H
  rankMap : V.Map ρ δ (V.app H δ)
  injective : V.InjOn ρ δ
  onto : V.Onto ρ δ (V.app H δ)
  filter : Set V.obj
  gen : Generic (levyOrder V δ) filter
  F : (extension (levyPresentation V δ) gen).obj
  table : moveAlphabet (extension (levyPresentation V δ) gen)
    ((checkInclusion (levyPresentation V δ) gen).j (V.app H δ)) F
  reads : moveReadback V gen ρ F
  offers : groundOffers V gen ρ F

theorem actualAlphabet.make [Countable V.obj] (w : Woodin V δ) :
    Nonempty (actualAlphabet V δ) := by
  obtain ⟨H,ρ,h,j,i,t,p⟩ := woodin_alphabet_readback w
  obtain ⟨G,g,_⟩ := generate (levyOrder V δ) (levy_empty V δ)
  obtain ⟨F,m,s⟩ := p G g
  exact ⟨H,ρ,h,j,i,t,G,g,F,m,s,s.offers w.1⟩


end IU13B2.Dyadic.InternalTree.Loom
