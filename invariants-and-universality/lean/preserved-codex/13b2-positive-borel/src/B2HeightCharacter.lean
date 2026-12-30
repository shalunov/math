import B2LowerOne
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

structure tightHeight (V : ZFCModel.{0}) (γ T x y A θ f : V.obj) : Prop where
  ord : V.Ordinal θ
  graph : V.Map f A θ
  bound : ∀ u v, linkedAt V V.omega γ T x y u v → V.mem u A ∧ V.mem v A
  strict : ∀ u v, linkedAt V V.omega γ T x y u v → V.mem (V.app f v) (V.app f u)
  cofinal : ∀ u, V.mem u A → ∀ β, V.mem β (V.app f u) →
    ∃ v, linkedAt V V.omega γ T x y u v ∧ ¬V.mem (V.app f v) β

theorem heightDiagram.tight (h : heightDiagram V γ T x y A θ f) :
    tightHeight V γ T x y A θ f :=
  ⟨h.ord,h.graph,h.bound,fun _ _ l => h.strict l,fun _ p _ a => h.cofinal p a⟩

theorem tightHeight.reads (h : tightHeight V γ T x y A θ f)
    (p : V.mem w A) : leastHeight V V.omega γ T x y w (V.app f w) := by
  refine ⟨⟨f,A,θ,h.ord,h.graph,(h.graph.2 _ p).2,?_⟩,?_⟩
  · intro u v l
    exact ⟨_,_,(h.graph.2 _ (h.bound _ _ l).1).2,(h.graph.2 _ (h.bound _ _ l).2).2,h.strict _ _ l⟩
  rintro β b ⟨g,B,δ,o,m,q,d⟩
  obtain ⟨Y,r⟩ := V.cut δ (push f (V.env g))
    (fun s => ∃ u a, V.atPair (s 1) u a ∧ V.atPair (s 2) u (s 0) ∧ V.mem (s 0) a)
    (by sets16410)
  change ∀ z, V.mem z Y ↔ V.mem z δ ∧ ∃ u a, V.atPair f u a ∧ V.atPair g u z ∧ V.mem z a at r
  have z := (r _).mpr ⟨(pair_domain m q).2,_,_,(h.graph.2 _ p).2,q,b⟩
  obtain ⟨j,i,k⟩ := V.laws.foundation _ (nonempty_set z)
  obtain ⟨ij,u,a,e,l,t⟩ := (r _).mp i
  rw [←map_at h.graph e] at t
  obtain ⟨v,y',x'⟩ := h.cofinal _ (pair_domain h.graph e).1 _ t
  obtain ⟨_,_,n,w',s⟩ := d _ _ y'
  rw [←(map_at m n),map_at m l] at s
  have va := (h.bound _ _ y').2
  have vj := (ord_compare (ord_mem h.ord (h.graph.2 _ va).1) (ord_mem o ij)).resolve_right x'
  exact k _ s ((r _).mpr ⟨(pair_domain m w').2,v,_,(h.graph.2 _ va).2,w',vj _ s⟩)


end IU13B2.Dyadic.InternalTree.Loom
