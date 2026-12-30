import B2FailedIssuer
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

structure heightDiagram (V : ZFCModel.{0}) (γ T x y A θ f : V.obj) : Prop where
  ord : V.Ordinal θ
  graph : V.Map f A θ
  bound : ∀ u v, linkedAt V V.omega γ T x y u v → V.mem u A ∧ V.mem v A
  reads : ∀ u, V.mem u A → leastHeight V V.omega γ T x y u (V.app f u)

theorem heightDiagram.strict (h : heightDiagram V γ T x y A θ f)
    (l : linkedAt V V.omega γ T x y u v) : V.mem (V.app f v) (V.app f u) :=
  (h.reads _ (h.bound _ _ l).1).drop l (h.reads _ (h.bound _ _ l).2)

theorem leastHeight.diagram (h : leastHeight V V.omega γ T x y w α) :
    ∃ A θ f, heightDiagram V γ T x y A θ f ∧ V.mem w A ∧ V.app f w = α := by
  obtain ⟨g,A,θ,ot,m,p,l⟩ := h.1
  obtain ⟨φ,c⟩ := leastHeight.formula 5 6 7 8 9 0 1
  obtain ⟨R,r⟩ := V.relate A θ (push V.omega (push γ (push T (push x (V.env y)))))
    (fun s => leastHeight V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1)) ⟨φ,c V⟩
  change V.Rel A θ R (fun u a => leastHeight V V.omega γ T x y u a) at r
  obtain ⟨f,q,d⟩ := select r (by
    intro v a
    have b : admitsHeight V V.omega γ T x y v (V.app g v) :=
      ⟨g,A,θ,ot,m,(m.2 _ a).2,l⟩
    obtain ⟨k,z⟩ := leastHeight.obtain b
    have u := (ord_compare z.1.ord ot).resolve_left
      (fun n => z.2 _ (n _ (m.2 _ a).1) b)
    exact ⟨k,u,z⟩)
  have e := (pair_domain m p).1
  refine ⟨A,θ,f,⟨ot,q,?_,d⟩,e,(d w e).unique h⟩
  intro u v g'
  obtain ⟨_,_,b,k,_⟩ := l _ _ g'
  exact ⟨(pair_domain m b).1,(pair_domain m k).1⟩


end IU13B2.Dyadic.InternalTree.Loom
