import B2UnequalSigns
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

theorem rankSplit.bit (h : rankSplit M γ T a b q w)
    (fork : ∀ r, IU11121.Forcing.Refines O r q → ∃ t u, bitFork M r b t u) :
    ∃ r s α β, bitFork M q b r s ∧ settles M γ T a b r w α ∧
      settles M γ T a b s w β ∧ α ≠ β := by
  obtain ⟨r,s,α,β,qr,qs,t,u,d,_⟩ := h
  obtain ⟨x,y,r₀,r₁,i,n,v,k,g₀,m⟩ := fork _ qr
  by_cases l : ∃ z, IU11121.Forcing.Refines O z s ∧ Belongs V M.edges z n b
  · obtain ⟨z,p',a'⟩ := l
    exact ⟨z,y,β,α,⟨p'.trans qs,r₁.trans qr,i,n,v,k,a',m⟩,u.down p',t.down r₁,Ne.symm d⟩
  exact ⟨x,s,α,β,⟨r₀.trans qr,qs,i,n,v,k,g₀,fun z a' b' => l ⟨z,a',b'⟩⟩,t.down r₀,u,d⟩

theorem settles.in_all_extensions (h : settles M γ T a b q w α)
    (g : Generic O S) (t : q ∈ S) {E' : ZFCModel.{0}} (j : Inclusion (extension M g) E') :
    leastHeight E' E'.omega (j.j (check M g γ)) (j.j (check M g T))
      (j.j (g.name a)) (j.j (g.name b)) (j.j (check M g w)) (j.j (check M g α)) :=
  ((settles.truth M g).mpr ⟨q,t,h⟩).image j

def splitValue (M : Presentation O) (γ T a b q w v : V.obj) :=
  ∃ r s α β ρ, bitFork M q b r s ∧ settles M γ T a b q v ρ ∧
    settles M γ T a b r w α ∧ settles M γ T a b s w β ∧ α ≠ β

theorem splitValue.varies [Countable V.obj] (h : splitValue M γ T a b q w v) :
    variesDecision M γ T a b w v q := by
  obtain ⟨_,_,_,_,_,k,d,x',y',n⟩ := h
  have l : rankSplit M γ T a b q w := ⟨_,_,_,_,k.1,k.2.1,x',y',n,k.separate⟩
  exact fun r => l.no_settle (r.mpr ⟨_,d⟩)


end IU13B2.Dyadic.InternalTree.Loom
