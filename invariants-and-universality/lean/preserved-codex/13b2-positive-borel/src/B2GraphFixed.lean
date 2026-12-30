import B2GraphSeed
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

variable {ℛ₀ : V.obj → V.obj → Prop} {l l' : Nat}

structure rootConstants (M : Presentation O) (π J I K L b f r s B : V.obj)
    (R : V.obj → V.obj → Prop) : Prop where
  poset : fixedAt V B R 6 M.carrier
  edges : fixedAt V B R 6 M.edges
  prefixMap : fixedAt V B R 6 π
  first : fixedAt V B R 6 J
  second : fixedAt V B R 6 I
  keys : fixedAt V B R 6 K
  other : fixedAt V B R 6 L
  name : fixedAt V B R 6 b
  pattern : fixedAt V B R 6 f
  left : fixedAt V B R 6 r
  right : fixedAt V B R 6 s

theorem decisionCodes.constants (κ z t₀ : V.obj)
    (c : decisionCodes M π J I K L b W B i r₁ f α β u v)
    (o : V.Ordinal i) (a : O.valid r₁) (d : O.valid r₂) :
    rootConstants M π J I K L b f r₁ r₂ B (graphSeed V B i κ z t₀) := by
  obtain ⟨X,R,F,T,g,h,_,y⟩ := c.codes
  have early (k) (w : V.mem k i) : graphSeed V B i κ z t₀ k k :=
    .inl ⟨rfl,.inr (.inl w)⟩
  have keep {x} (w : V.mem x T) :=
    tape_parameter_fixed h (early _ c.early.1) (early _ c.early.2.1)
      (.inl ⟨rfl,.inl rfl⟩) (fun _ l => early _ (o.1 _ c.early.1 _ l)) w
  have p : markedPacket M α X R β F B T g (V.ordered π (V.ordered J I))
      (V.ordered K L) (V.ordered b (V.power W)) := h
  obtain ⟨s₁,s₂,x₁,x₂,x₃⟩ := p.fields
  obtain ⟨pp,ji⟩ := decisionPair h.trans x₁
  obtain ⟨jj,ii⟩ := decisionPair h.trans ji
  obtain ⟨kk,ll⟩ := decisionPair h.trans x₂
  exact ⟨keep s₁,keep s₂,keep pp,keep jj,keep ii,keep kk,keep ll,
    keep (decisionPair h.trans x₃).1,keep (y ▸ (h.map.2 _ c.right).1),
    keep (h.trans _ s₁ _ ((M.valid _).mpr a)),keep (h.trans _ s₁ _ ((M.valid _).mpr d))⟩

theorem fixedAt.cons (h : fixedAt V B ℛ₀ l a)
    (r : ∀ n, fixedAt V B ℛ₀ l (s n)) (n : Nat) :
    fixedAt V B ℛ₀ l (push a s n) := by
  cases n with
  | zero => exact h
  | succ n => exact r n


end IU13B2.Dyadic.InternalTree.Loom
