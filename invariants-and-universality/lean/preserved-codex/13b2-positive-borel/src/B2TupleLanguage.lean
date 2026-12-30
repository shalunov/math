import B2PaddedTuple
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

def readsRegion (V : ZFCModel.{0}) (B i κ χ U C₀ S₀ m D : V.obj) :=
  ∃ e c, earlyRow V B i U e ∧ V.mem c C₀ ∧
    ∀ z, risingTuple V m χ z → ∀ a, paddedTuple V U m κ e z a →
      (V.mem z D ↔ V.atPair S₀ c a)

theorem sameType.padded (h : sameType V U C₀ S₀ B i m κ z t₀)
    (p : earlyRow V B i U e) (r : paddedTuple V U m κ e z a) (q : paddedTuple V U m κ e t₀ b) :
    ∀ c, V.mem c C₀ → (V.atPair S₀ c a ↔ V.atPair S₀ c b) := by
  apply h _ _ r.1 q.1
  intro k v
  by_cases g₀ : V.mem k (V.succ m)
  · rcases (V.mem_succ _ _).mp g₀ with w|rfl
    · exact .inr ⟨k,w,(r.2.2.1 _ w).symm,(q.2.2.1 _ w).symm⟩
    exact .inl ⟨r.2.1.trans q.2.1.symm,.inr (.inr r.2.1)⟩
  have x' := r.2.2.2 _ v g₀
  refine .inl ⟨x'.trans (q.2.2.2 _ v g₀).symm,?_⟩
  rw [x']
  exact (p.2 _ v).imp id Or.inl

theorem silverFrame.disagreement (h : silverFrame V B 𝒥₀ i κ χ j U O₀ C₀ E₀ S₀)
    (mw : V.mem m V.omega) (a : risingTuple V m χ z) (b : risingTuple V m χ t₀)
    (y₀ : V.mem z D) (y₁ : ¬V.mem t₀ D) : ¬ readsRegion V B i κ χ U C₀ S₀ m D := by
  rintro ⟨e,c,d,v,l⟩
  obtain ⟨r,r₀⟩ := h.pad mw a d
  obtain ⟨q,q₀⟩ := h.pad mw b d
  exact y₁ ((l _ b _ q₀).mpr (((h.fullType mw a b).padded d r₀ q₀ c v).mp
    ((l _ a _ r₀).mp y₀)))


end IU13B2.Dyadic.InternalTree.Loom
