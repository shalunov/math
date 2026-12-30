import B2HeightLanguage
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
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}

noncomputable def heightLanguage : Formula := (leastHeight.formula 0 1 2 3 4 5 6).choose

def heightArgs {D : Type} (o γ T a b u v : D) : Nat → D :=
  push o (push γ (push T (push a (push b (push u (fun _ => v))))))

def settlesAt (V : ZFCModel.{0}) (C₀ E o γ T a b p w α : V.obj) :=
  ∃ u v, Checked V C₀ w u ∧ Checked V C₀ α v ∧
    Interpret V E (heightArgs o γ T a b u v) heightLanguage p

noncomputable def settles (M : Presentation O) (γ T a b p w α : V.obj) :=
  settlesAt V M.carrier M.edges (oldLabel M V.omega) (oldLabel M γ) (oldLabel M T) a b p w α

theorem settles.truth (M : Presentation O) (g : Generic O S) :
    leastHeight (extension M g) (extension M g).omega (check M g γ) (check M g T)
      (g.name a) (g.name b) (check M g w) (check M g α) ↔
      ∃ p ∈ S, settles M γ T a b p w α := by
  have read (u v) (k : Checked V M.carrier w u) (e : Checked V M.carrier α v) :
      leastHeight (extension M g) (extension M g).omega (check M g γ) (check M g T)
        (g.name a) (g.name b) (check M g w) (check M g α) ↔
      ∃ p ∈ S, Interpret V M.edges (heightArgs (oldLabel M V.omega)
        (oldLabel M γ) (oldLabel M T) a b u v) heightLanguage p := by
    let s' := heightArgs (oldLabel M V.omega) (oldLabel M γ) (oldLabel M T) a b u v
    have t := ((leastHeight.formula 0 1 2 3 4 5 6).choose_spec (extension M g)
      (g.name ∘ s')).symm.trans (satisfaction M g heightLanguage s')
    have z : check M g V.omega = (extension M g).omega := (checkInclusion M g).natural
    simp only [s',heightArgs,Function.comp,push,oldLabel.value,z,← check_eq M g k,← check_eq M g e] at t
    exact t
  constructor
  · intro h
    obtain ⟨u,k⟩ := labels_total V M.carrier w
    obtain ⟨v,e⟩ := labels_total V M.carrier α
    obtain ⟨p,l,d⟩ := (read u v k e).mp h
    exact ⟨p,l,u,v,k,e,d⟩
  rintro ⟨p,l,u,v,k,e,d⟩
  exact (read u v k e).mpr ⟨p,l,d⟩

theorem settles.down (h : settles M γ T a b p w α)
    (k : IU11121.Forcing.Refines O q p) : settles M γ T a b q w α := by
  obtain ⟨u,v,t,r,d⟩ := h
  exact ⟨u,v,t,r,(interpret_iff M _ _ k.1).mpr (IU11121.Forcing.monotone _ _ _
    ((interpret_iff M _ _ k.2.1).mp d) k)⟩

end IU13B2.Dyadic.InternalTree.Loom
