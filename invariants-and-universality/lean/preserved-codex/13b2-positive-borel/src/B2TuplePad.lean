import B2TupleAssign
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
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

variable {C : V.obj} {𝓖 : SharpTruthFrame V U B}

theorem shiftIndex (m : V.Map A V.omega V.omega) :
    ∃ D, V.Map D V.omega V.omega ∧ ∀ i, V.mem i V.omega → V.app D i = V.succ (V.app A i) := by
  obtain ⟨D,r⟩ := V.relate V.omega V.omega (V.env A)
    (fun s => ∃ j, V.atPair (s 2) (s 0) j ∧ s 1 = V.succ j) (by sets16410)
  change V.Rel V.omega V.omega D (fun i y => ∃ j, V.atPair A i j ∧ y = V.succ j) at r
  obtain ⟨u,t⟩ := r.map (by
    intro i w
    refine ⟨_,V.laws.infinity.1.2 _ (m.2 _ w).1,⟨_,(m.2 _ w).2,rfl⟩,?_⟩
    rintro _ _ ⟨j,v,rfl⟩
    rw [map_at m v])
  refine ⟨D,u,?_⟩
  intro i w
  obtain ⟨j,v,q⟩ := t i w
  rwa [map_at m v]

theorem jointInput.prepend (j : jointInput V B U i m κ z t₀ x y A)
    (mw : V.mem m V.omega) (l : V.mem a U) (r : V.mem b U) (d : allowedAt V B i m κ z t₀ a b) :
    ∃ X Y D, jointInput V B U i m κ z t₀ X Y D ∧
      sharpExternalEnv V X = push a (sharpExternalEnv V x) ∧
      sharpExternalEnv V Y = push b (sharpExternalEnv V y) := by
  obtain ⟨X,p,u,g⟩ := sharp_internal_push l j.left
  obtain ⟨Y,q,v,h⟩ := sharp_internal_push r j.right
  obtain ⟨D,t,s⟩ := shiftIndex j.index
  refine ⟨X,Y,D,⟨p,q,?_,t,?_,?_⟩,?_,?_⟩
  · intro k w
    have cases : k = V.empty ∨ ∃ n, V.mem n V.omega ∧ k = V.succ n := by
      exact V.induct (push V.empty (V.env V.omega))
        (fun a => a 0 = a 1 ∨ ∃ n, V.mem n (a 2) ∧ a 0 = V.succ n)
        (by sets16410) (.inl rfl) (fun _ l _ => .inr ⟨_,l,rfl⟩) k w
    rcases cases with rfl|⟨n,b,rfl⟩
    · rwa [u,v]
    rw [g _ b,h _ b]
    exact j.allowed _ b
  · intro k w
    have kw := V.omega_ord.1 _ mw _ w
    rw [s _ kw,g _ (j.index.2 _ kw).1,j.first _ w]
  · intro k w
    have kw := V.omega_ord.1 _ mw _ w
    rw [s _ kw,h _ (j.index.2 _ kw).1,j.second _ w]
  · funext n
    cases n with
    | zero => exact u
    | succ n => exact g _ (sharp_tag_natural V n)
  funext n
  cases n with
  | zero => exact v
  | succ n => exact h _ (sharp_tag_natural V n)


end IU13B2.Dyadic.InternalTree.Loom
