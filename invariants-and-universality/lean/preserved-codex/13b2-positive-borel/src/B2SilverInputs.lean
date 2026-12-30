import B2SilverContext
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

theorem decisionPair (t : V.isTrans U) (h : V.mem (V.ordered a b) U) :
    V.mem a U ∧ V.mem b U := by
  have q := t _ h _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact ⟨t _ q _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),
    t _ q _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

theorem silverContext.fields (h : silverContext M π J I K L b W B i κ χ j U O₀ C₀ E₀ S₀ 𝒥₀) :
    V.mem M.carrier U ∧ V.mem M.edges U ∧ V.mem π U ∧ V.mem J U ∧ V.mem I U ∧
    V.mem K U ∧ V.mem L U ∧ V.mem b U ∧ V.mem (V.power W) U := by
  obtain ⟨u,v⟩ := decisionPair h.trans h.stock
  obtain ⟨p,e⟩ := decisionPair h.trans u
  obtain ⟨s₁,s₂⟩ := decisionPair h.trans v
  obtain ⟨x,y⟩ := decisionPair h.trans s₁
  obtain ⟨p₁,p₂⟩ := decisionPair h.trans x
  obtain ⟨r₁,r₂⟩ := decisionPair h.trans p₂
  obtain ⟨k,l⟩ := decisionPair h.trans y
  exact ⟨p,e,p₁,r₁,r₂,k,l,decisionPair h.trans s₂⟩

theorem silverContext.inputs (h : silverContext M π J I K L b W B i κ χ j U O₀ C₀ E₀ S₀ 𝒥₀)
    (v : O.valid q) (w₁ : V.mem n V.omega) (w₂ : V.mem m V.omega)
    (c : V.Product V.omega m F) (d : V.Map f n F) : V.mem q U ∧ V.mem f U := by
  obtain ⟨p,_,_,_,_,_,_,_,u⟩ := h.fields
  obtain ⟨Z,z,e⟩ := h.pattern
  refine ⟨h.trans _ p _ ((M.valid _).mpr v),h.trans _ u _ ((V.laws.power_spec _ _).mpr ?_)⟩
  intro a x
  obtain ⟨k,l,rfl⟩ := d.1 _ x
  refine (product_entry e _ _).mpr ⟨V.omega_ord.1 _ w₁ _ l,?_⟩
  obtain ⟨_,_,r,t,s₁⟩ := (c _).mp (d.2 _ l).1
  rw [s₁]
  exact (product_entry z _ _).mpr ⟨r,V.omega_ord.1 _ w₂ _ t⟩

end IU13B2.Dyadic.InternalTree.Loom
