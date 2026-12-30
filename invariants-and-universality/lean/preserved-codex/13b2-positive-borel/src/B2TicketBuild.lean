import B2TicketGrammar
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

theorem ticketProgram.patch (p : ticketProgram V P e k) (prod : V.Product V.omega V.omega P)
    (h : rootedAt V e i C b) (aw : V.mem a V.omega) :
    ∃ u K, ticketProgram V P u K ∧ patched V e i C b a u := by
  obtain ⟨u,um,read⟩ := patchAt.make h p prod aw
  obtain ⟨K,Km,old,b₀,b₁,b₂⟩ := patchRank.make h p
  have d := patched.make h read
  refine ⟨u,K,⟨um,Km,d.grammar p,?_⟩,d⟩
  intro t x y l r ct v f g
  rw [← map_at Km f,← map_at Km g]
  have m := (V.mem_succ (V.app k i) (V.app k i)).mpr (.inr rfl)
  rcases (read _ _ _).mp v with ⟨xc,s⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|
      ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,rfl,rfl⟩
  · have yc := (h.closed _ _ _ xc s).2.2 ct
    rw [old _ xc,old _ yc]
    exact p.rk _ _ _ _ _ ct s (p.rank.2 _ (h.nat xc)).2 (p.rank.2 _ (h.nat yc)).2
  · exact (sharp_atomic_tag_not_child V (by decide) ct).elim
  · exact (sharp_atomic_tag_not_child V (by decide) ct).elim
  · rwa [b₀,b₁]
  · rwa [old _ h.start,b₁]
  rwa [old _ h.start,b₂]


end IU13B2.Dyadic.InternalTree.Loom
