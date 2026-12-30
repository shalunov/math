import B2TicketAll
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

theorem syntaxFor.append (syn : syntaxFor 𝓖 P) (hc : V.mem c 𝓖.C)
    (aw : V.mem a V.omega) :
    (∃ l, V.mem l 𝓖.C ∧ ∀ x, V.mem x 𝓖.E → (V.atPair 𝓖.S l x ↔
      (V.mem (V.app x a) (V.app x V.empty) → V.atPair 𝓖.S c x))) ∧
    (∃ d, V.mem d 𝓖.C ∧ ∀ x, V.mem x 𝓖.E → (V.atPair 𝓖.S d x ↔
      ∀ z f, V.mem z U → V.mem f 𝓖.E → sharpAssignmentPush V x f z → V.atPair 𝓖.S c f)) := by
  obtain ⟨e,k,i,em,km,iw,rfl,rk,gr⟩ := (syn.2.1 c).mp hc
  have p : ticketProgram V P e k := ⟨em,km,gr,rk⟩
  obtain ⟨C,b,j,d,r,t⟩ := sharp_rooted_literal_reads syn.1 em km gr rk iw
  have h : rootedAt V e i C b := ⟨j,d,r,t⟩
  obtain ⟨u,K,p',pr⟩ := p.patch syn.1 h aw
  have z := V.laws.infinity.1.2 _ h.finite
  exact ⟨⟨_,p'.node syn z,fun _ => pr.implies syn p p' h aw⟩,
    ⟨_,p'.node syn (V.laws.infinity.1.2 _ z),fun _ => pr.universal syn p p' h⟩⟩

def readsSet (V : ZFCModel.{0}) (A n x y : V.obj) :=
  ∀ i j v, V.mem i n → V.atPair A i j → V.atPair x j v → V.mem v y

theorem readsSet.succ (m : V.Map A V.omega V.omega) (u : V.Map x V.omega U)
    (h : V.mem n V.omega) :
    readsSet V A (V.succ n) x y ↔ readsSet V A n x y ∧ V.mem (V.app x (V.app A n)) y := by
  constructor
  · intro l
    exact ⟨fun i j v k => l i j v ((V.mem_succ _ _).mpr (.inl k)),
      l _ _ _ ((V.mem_succ _ _).mpr (.inr rfl)) (m.2 _ h).2 (u.2 _ (m.2 _ h).1).2⟩
  rintro ⟨l,z⟩ i j v k a b
  rcases (V.mem_succ _ _).mp k with w|rfl
  · exact l i j v w a b
  rwa [map_at m a,map_at u b] at z


end IU13B2.Dyadic.InternalTree.Loom
