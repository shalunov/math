import B2InnerMaximum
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

theorem totalCover.includes (c : totalCover V γ T x y A θ G) (o : V.Ordinal θ)
    (h : heightDiagram V γ T x y B δ f)
    (p : V.mem w A) (b : V.mem w B) (a : V.mem (V.app f w) θ) :
    V.atPair G w (V.app f w) := by
  by_contra ne
  obtain ⟨D,r⟩ := V.cut θ (push A (push f (V.env G)))
    (fun s => ∃ u, V.mem u (s 1) ∧ V.atPair (s 2) u (s 0) ∧ ¬ V.atPair (s 3) u (s 0))
    (by sets16410)
  change ∀ z, V.mem z D ↔ V.mem z θ ∧ ∃ u, V.mem u A ∧ V.atPair f u z ∧ ¬V.atPair G u z at r
  have d := (r _).mpr ⟨a,w,p,(h.graph.2 _ b).2,ne⟩
  obtain ⟨z,q,m⟩ := V.laws.foundation _ (nonempty_set d)
  obtain ⟨zt,u,ua,v,n⟩ := (r z).mp q
  apply n
  apply c.add _ ua _ zt
  intro t ta l
  have s₁ := h.strict l
  rw [map_at h.graph v] at s₁
  refine ⟨_,s₁,?_⟩
  by_contra y₀
  exact m _ s₁ ((r _).mpr ⟨o.1 _ zt _ s₁,t,ta,(h.graph.2 _ (h.bound _ _ l).2).2,y₀⟩)

theorem SharpActualInnerZF.realizes (h : SharpActualInnerZF V ℐ)
    (g₀ : ℐ γ) (t₀ : ℐ T) (u : ℐ x) (v : ℐ y) (a : ℐ A) 
    (p : V.mem w A) (l : leastHeight V V.omega γ T x y w α) :
    ∃ G, ℐ G ∧ heightCover V γ T x y A (V.succ α) G ∧ V.atPair G w α := by
  have o := ordinal_succ_native l.1.ord
  obtain ⟨G,e,c⟩ := h.maximum g₀ t₀ u v a (h.ordinals _ o)
  refine ⟨G,e,c.sound,?_⟩
  obtain ⟨_,_,_,d,b,rfl⟩ := l.diagram
  exact c.includes o d p b ((V.mem_succ _ _).mpr (.inr rfl))


end IU13B2.Dyadic.InternalTree.Loom
