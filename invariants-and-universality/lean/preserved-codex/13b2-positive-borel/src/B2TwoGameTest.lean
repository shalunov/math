import B2SettledAlternatives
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

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

variable {V₀ E₁ E₂ o c' : V.obj}

variable {a' : actualAlphabet V δ} {G' D' T' U' γ' : N₀.obj}

variable {P' I' : a'.ext.obj}

def twoGameTest (V : ZFCModel.{0}) (δ R N : V.obj) :=
  let M := levyPresentation V δ
  (namedBarrier M R ∨ namedBarrier M N) ∨
    ∃ ξ P Q ζ T U, projectionWitness M R ξ P Q ∧ projectionWitness M N ζ T U ∧
      (noTable V R ∨ noTable V N) ∧
      ∀ a : actualAlphabet V δ, ∃ d, ∀ H, V.sub H (V.app a.H δ) → ∃ κ, V.Card κ ∧
        ∀ θ, V.Ordinal θ → V.mem δ θ → ∃ L F I, moveSystem a H κ θ d L ∧
          issuerRun a d L F I ∧ stableOffers a.ext (a.emb.j L) a.F F I (a.emb.j d) ∧
          localSigns a d L F I R ξ P Q ∧ localSigns a d L F I N ζ T U ∧
          ((noTable V R ∧ policySplit a d L F I ξ P Q) ∨
            (noTable V N ∧ policySplit a d L F I ζ T U))

theorem compare_two_games [Countable V.obj] (w : Woodin V δ) (t : allLiteralTails V)
    (r : originalSign V R) (s : originalSign V N)
    (n : noTable V R ∨ noTable V N) : twoGameTest V δ R N := by
  let M := levyPresentation V δ
  rcases r.tracked t M with ⟨ξ,P,Q,p⟩|e
  · rcases s.tracked t M with ⟨ζ,T,U,q⟩|e'
    · refine .inr ⟨ξ,P,Q,ζ,T,U,p,q,n,?_⟩
      intro a
      obtain ⟨d,b⟩ := a.common w
      refine ⟨d,?_⟩
      intro H k
      obtain ⟨κ,y,l⟩ := b H k
      refine ⟨κ,y,?_⟩
      intro θ u v
      obtain ⟨L,F,I,j,o,_,f,z⟩ := l θ u v
      obtain ⟨a₁,b₁⟩ := z R ξ P Q p
      obtain ⟨a₂,b₂⟩ := z N ζ T U q
      exact ⟨L,F,I,j,o,f,a₁,a₂,n.imp (fun g => ⟨g,b₁ g.failure⟩) (fun g => ⟨g,b₂ g.failure⟩)⟩
    exact .inl (.inr e'.named)
  exact .inl (.inl e.named)

def testedFailure (M : Presentation O) (g : Generic O S) (δ : (extension M g).obj) :=
  let E := extension M g
  ∃ X π f k R N,
    (∀ r, E.mem r X → ∃ x y, E.mem x (C E) ∧ E.mem y (C E) ∧ r = E.ordered x y) ∧
    vertical E X ∧ closedTests E X ∧ ¬planeBorel E X ∧ mountedSigns E X ∧ Grid E π ∧
    finalPair M g X π f k R N ∧ originalSign E R ∧ originalSign E N ∧
    (noTable E R ∨ noTable E N) ∧ twoGameTest E δ R N

theorem blockedPair.tested [Countable (extension M g).obj] {δ : (extension M g).obj}
    (w : Woodin (extension M g) δ) (t : allLiteralTails (extension M g))
    (h : blockedPair M g δ) : testedFailure M g δ := by
  obtain ⟨X,π,f,k,R,N,a,e,u,l,m,z,q,r,s,_,_,b⟩ := h
  have y := b.imp And.left And.left
  exact ⟨X,π,f,k,R,N,a,e,u,l,m,z,q,r,s,y,compare_two_games w t r s y⟩

end IU13B2.Dyadic.InternalTree.Loom
