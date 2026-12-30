import B2FailureFormula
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
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}

def failureSpec (φ : Formula) :=
  ∀ (V : ZFCModel.{0}) (s : Nat → V.obj),
    φ.holds V.mem s ↔ missingPair V (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)

noncomputable def failureLanguage : Formula := missingPair.formula.choose

theorem failureLanguage.spec : failureSpec failureLanguage := missingPair.formula.choose_spec

noncomputable def oldLabel (M : Presentation O) (u : V.obj) :=
  (labels_total V M.carrier u).choose

theorem oldLabel.value (M : Presentation O) (g : Generic O S) (u : V.obj) :
    g.name (oldLabel M u) = check M g u :=
  (check_eq M g (labels_total V M.carrier u).choose_spec).symm

noncomputable def failureNames (M : Presentation O) (γ T U a b : V.obj) :=
  push (oldLabel M V.omega) (push (oldLabel M γ) (push (oldLabel M T)
    (push (oldLabel M U) (push a (fun _ => b)))))

def forcesGap (M : Presentation O) (γ T U a b p : V.obj) :=
  O.valid p ∧ Forces O (failureNames M γ T U a b) failureLanguage p

theorem forcesGap.truth (h : signedTrees V R γ T U) (M : Presentation O) (g : Generic O S) :
    freshGap (checkInclusion M g) γ T U (g.name a) (g.name b) ↔
      ∃ p ∈ S, forcesGap M γ T U a b p := by
  let ι := checkInclusion M g
  let E := extension M g
  have t := (failureLanguage.spec E (g.name ∘ failureNames M γ T U a b)).symm.trans
    (g.truth _ failureLanguage)
  have ω : check M g V.omega = E.omega := ι.natural
  simp only [failureNames,Function.comp,push,oldLabel.value,ω] at t
  constructor
  · rintro ⟨x,y,_,m,n⟩
    obtain ⟨p,v,k⟩ := t.mp ⟨(E.laws.power_spec _ _).mp x,(E.laws.power_spec _ _).mp y,m,n⟩
    exact ⟨p,v,g.valid _ v,k⟩
  rintro ⟨p,v,_,k⟩
  obtain ⟨x,y,m,n⟩ := t.mpr ⟨p,v,k⟩
  exact h.gap ι ((E.laws.power_spec _ _).mpr x) ((E.laws.power_spec _ _).mpr y) m n

end IU13B2.Dyadic.InternalTree.Loom
