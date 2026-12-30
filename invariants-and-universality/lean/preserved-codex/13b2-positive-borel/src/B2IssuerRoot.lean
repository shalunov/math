import B2AlphabetMoves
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

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

def reflexiveInclusion (V : ZFCModel.{0}) : Inclusion V V where
  j := id
  inj := fun _ _ e => e
  members := fun _ t => ⟨fun v => ⟨_,v,rfl⟩,by rintro ⟨x,v,rfl⟩; exact v⟩

theorem localMove.root (a : localMove V δ W H κ ℓ θ R Y j A) :
    ∃ π, Elementary V A (V.app j A) π ∧ V.sub π j ∧
      ∀ {M : ZFCModel.{0}} (ι : Inclusion V M),
        NominalOldStep ι A a.T a.f (ι.j (V.app j A)) (ι.j π) ∧
        ∃ k, Elementary M (ι.j a.T) (ι.j (V.app j A)) k ∧
          ∀ x, M.mem x (ι.j A) → M.app k (M.app (ι.j a.f) x) = M.app (ι.j π) x := by
  obtain ⟨π,_,r,s,_⟩ := actual_aligned_issuer (reflexiveInclusion V) a.issuer
    a.before a.after a.step.1 a.edge
  change Elementary V A (V.app j A) π at r
  change V.sub π j at s
  refine ⟨π,r,s,?_⟩
  intro M ι
  obtain ⟨u,k,_,_,g,l,q,p⟩ := actual_aligned_issuer ι a.issuer a.before
    a.after a.step.1 a.edge
  have e := q _ (lift_map ι r.1) (old_subset ι s)
  subst u
  exact ⟨p,k,g,l⟩

theorem localMove.uniqueness (a : localMove V δ W H κ ℓ θ R Y j A)
    (m : localMove V δ W H κ ℓ θ R Y j A) :
    a.T = m.T ∧ a.f = m.f ∧ a.q = m.q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,o,c⟩ := actual_aligned_chosen a.issuer
    a.before a.after a.step.1 a.edge
  exact actual_aligned_edge a.issuer.h a.issuer.v a.issuer.θo a.issuer.δθ
    a.issuer.ax m.after m.step.1 o c m.edge


end IU13B2.Dyadic.InternalTree.Loom
