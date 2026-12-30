import B2TicketOld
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

theorem patch_tag_eq (V : ZFCModel.{0}) (l r : Nat) :
    sharpTag V l = sharpTag V r ↔ l = r := (sharp_tag_injective V).eq_iff

theorem patched.atom (syn : syntaxFor 𝓖 P) (p' : ticketProgram V P u K)
    (h : rootedAt V e i C b) (d : patched V e i C b a u)
    (aw : V.mem a V.omega) (xg : V.mem x 𝓖.E) :
    V.atPair 𝓖.S (ticketNode V u K b) x ↔ V.mem (V.app x a) (V.app x V.empty) := by
  have none : ∀ t, t = sharpTag V 5 ∨ t = sharpTag V 6 ∨ t = sharpTag V 7 →
      ∀ v, ¬sharpTagAt V u t b v := by
    rintro t (rfl|rfl|rfl) v <;> simp [d.test,patch_tag_eq]
  refine (sharp_root_atomic_truth 𝓖 syn none (p'.node syn h.finite) xg).trans ?_
  obtain ⟨_,_,el,er,ml,mr,mk,_,_,_⟩ := (show syntaxFor 𝓖 P from syn)
  have l := 𝓖.env _ xg
  change sharpAtomic V 𝓖.EL 𝓖.ER 𝓖.ML 𝓖.MR 𝓖.Mk B (ticketNode V u K b) x ↔ _
  simp [sharpAtomic,ticket_atom syn p' h.finite el,ticket_atom syn p' h.finite er,
    ticket_atom syn p' h.finite ml,ticket_atom syn p' h.finite mr,
    ticket_atom syn p' h.finite mk,d.test,patch_tag_eq]
  constructor
  · rintro ⟨v,s,y,t,n⟩
    rwa [map_at l s,map_at l t]
  exact fun r => ⟨_,(l.2 _ aw).2,_,(l.2 _ V.laws.infinity.1.1).2,r⟩

theorem ticket_blank (syn : syntaxFor 𝓖 P) (p : ticketProgram V P u K)
    (n : V.mem j V.omega)
    (nl : ∀ a, ¬sharpTagAt V u (sharpTag V 0) j a)
    (nm : ∀ a, ¬sharpTagAt V u (sharpTag V 2) j a)
    (nk : ∀ a, ¬sharpTagAt V u (sharpTag V 4) j a) (x : V.obj) :
    ¬V.mem (V.ordered (ticketNode V u K j) x) 𝓖.A := by
  intro e
  obtain ⟨_,c,z,q,f⟩ := (𝓖.atomic _).mp e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) q
  obtain ⟨_,_,el,_,ml,_,mk,_,_,_⟩ := (show syntaxFor 𝓖 P from syn)
  rcases f with ⟨_,_,_,l,_⟩|⟨_,_,_,_,l,_⟩|⟨_,_,l,_⟩
  · exact nl _ ((ticket_atom syn p n el).mp l)
  · exact nm _ ((ticket_atom syn p n ml).mp l)
  exact nk _ ((ticket_atom syn p n mk).mp l)


end IU13B2.Dyadic.InternalTree.Loom
