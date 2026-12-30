import B2TicketImplies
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

theorem patched.universal (syn : syntaxFor 𝓖 P) (p : ticketProgram V P e k)
    (p' : ticketProgram V P u K) (h : rootedAt V e i C b)
    (d : patched V e i C b a u) (xg : V.mem x 𝓖.E) :
    V.atPair 𝓖.S (ticketNode V u K (V.succ (V.succ b))) x ↔
      ∀ z f, V.mem z U → V.mem f 𝓖.E → sharpAssignmentPush V x f z →
        V.atPair 𝓖.S (ticketNode V e k i) f := by
  have n := V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ h.finite)
  have c := p'.node syn n
  have w := (𝓖.nodes _).mpr ⟨_,_,c,xg,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,fl,_,bd⟩ := (show syntaxFor 𝓖 P from syn)
  have zero := ticket_blank syn p' n (by simp [d.univ,patch_tag_eq])
    (by simp [d.univ,patch_tag_eq]) (by simp [d.univ,patch_tag_eq]) x
  have z₁ (y) : ¬V.atPair 𝓖.L (V.ordered (ticketNode V u K (V.succ (V.succ b))) x) y := by
    simp [ticket_link c xg 𝓖.left fl,ticket_child syn p' n fl,d.univ,patch_tag_eq]
  have body (j) : V.atPair 𝓖.Bdy (ticketNode V u K (V.succ (V.succ b))) j ↔
      j = ticketNode V u K i := by
    simp [ticket_child syn p' n bd,d.univ]
  have all := (𝓖.quant _).mpr ⟨w,_,_,_,rfl,(body _).mpr rfl⟩
  change V.mem (V.ordered _ x) 𝓖.S ↔ _
  rw [𝓖.truth,and_iff_right w,sharpTruthStep,or_iff_right zero,
    or_iff_right (by rintro ⟨l,_,r,_⟩; exact z₁ l r),and_iff_right all]
  constructor
  · intro l z f zu fg push₀
    have t := (𝓖.nodes _).mpr ⟨_,_,p'.node syn (h.nat h.start),fg,rfl⟩
    exact (d.preserve syn p p' h fg).mpr (l _ ((𝓖.body _ _ w t).mpr
      ⟨_,_,_,_,_,rfl,rfl,(body _).mpr rfl,zu,push₀⟩))
  intro l j r
  have t := (𝓖.children _ _ w (.inr (.inr r))).1
  obtain ⟨a',b',s',f,z,e',rfl,bd',zu,push₀⟩ := (𝓖.body _ _ w t).mp r
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e'
  obtain rfl := (body _).mp bd'
  have fg := ((product_entry 𝓖.nodes _ _).mp t).2
  exact (d.preserve syn p p' h fg).mp (l z f zu fg push₀)


end IU13B2.Dyadic.InternalTree.Loom
