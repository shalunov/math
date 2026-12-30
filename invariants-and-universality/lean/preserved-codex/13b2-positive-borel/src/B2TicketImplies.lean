import B2TicketAtom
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

theorem ticket_link (c : V.mem z 𝓖.C) (g : V.mem x 𝓖.E)
    (l : V.Rel 𝓖.D 𝓖.D R (fun p q => ∃ c d a, p = V.ordered c a ∧
      q = V.ordered d a ∧ V.atPair F c d))
    (r : V.Rel 𝓖.C 𝓖.C F (sharpChildRead V v)) :
    V.atPair R (V.ordered z x) y ↔ ∃ w, y = V.ordered w x ∧ V.atPair F z w := by
  have n := (𝓖.nodes _).mpr ⟨_,_,c,g,rfl⟩
  constructor
  · intro f
    obtain ⟨m,d,u,q,h,k⟩ := (l.2 _ _ n (sharp_rel_bound_cross l f).2).mp f
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) q
    exact ⟨d,h,k⟩
  rintro ⟨w,rfl,m⟩
  have d := (𝓖.nodes _).mpr ⟨_,_,(sharp_rel_bound_cross r m).2,g,rfl⟩
  exact (l.2 _ _ n d).mpr ⟨z,w,x,rfl,rfl,m⟩

theorem patched.implies (syn : syntaxFor 𝓖 P) (p : ticketProgram V P e k)
    (p' : ticketProgram V P u K) (h : rootedAt V e i C b)
    (d : patched V e i C b a u) (aw : V.mem a V.omega) (xg : V.mem x 𝓖.E) :
    V.atPair 𝓖.S (ticketNode V u K (V.succ b)) x ↔
      (V.mem (V.app x a) (V.app x V.empty) → V.atPair 𝓖.S (ticketNode V e k i) x) := by
  have n := V.laws.infinity.1.2 _ h.finite
  have c := p'.node syn n
  obtain ⟨_,_,_,_,_,_,_,fl,fr,bd⟩ := (show syntaxFor 𝓖 P from syn)
  have zero := ticket_blank syn p' n (by simp [d.step,patch_tag_eq])
    (by simp [d.step,patch_tag_eq]) (by simp [d.step,patch_tag_eq]) x
  have empty : ¬V.mem (V.ordered (ticketNode V u K (V.succ b)) x) 𝓖.Q := by
    intro l
    obtain ⟨_,m,j,y,t,r⟩ := (𝓖.quant _).mp l
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t
    simp [ticket_child syn p' n bd,d.step,patch_tag_eq] at r
  rw [← d.atom syn p' h aw xg,d.preserve syn p p' h xg]
  unfold Sets.atPair
  rw [𝓖.truth,and_iff_right ((𝓖.nodes _).mpr ⟨_,_,c,xg,rfl⟩)]
  simp [sharpTruthStep,zero,empty,ticket_link c xg 𝓖.left fl,ticket_link c xg 𝓖.right fr,
    ticket_child syn p' n fl,ticket_child syn p' n fr,d.step,patch_tag_eq]


end IU13B2.Dyadic.InternalTree.Loom
