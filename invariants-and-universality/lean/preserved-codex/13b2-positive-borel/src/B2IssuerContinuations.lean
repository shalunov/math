import B2CanonicalStage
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

variable {a' : actualAlphabet V δ}

variable {P' I' : a'.ext.obj}

open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {O' C' S' : V.obj}

structure readyStage (V : ZFCModel.{0}) (δ W H κ A x : V.obj) : Prop where
  small : V.mem A (V.app W δ)
  trans : V.isTrans A
  critical : V.mem κ A
  test : V.mem x A
  bits : ∀ i, V.mem i κ → (V.mem i H ↔ V.mem i x)
  comparisons : ∀ i z, V.mem i κ → V.mem z κ → (V.atPair H i z ↔ V.atPair x i z)

theorem comparedBase.ready (c : comparedBase V δ W H κ A x) : readyStage V δ W H κ A x :=
  ⟨c.small,c.trans,c.critical,c.test,c.bits,c.comparisons⟩

structure copiedTest (m : localMove V δ W H κ ℓ θ R Y j A) (x : V.obj) : Prop where
  fixed : ∀ i, V.mem i κ → V.app m.f i = i
  bound : V.sub ℓ (V.app m.f κ)
  moves : V.mem κ (V.app m.f κ)
  bits : ∀ i, V.mem i ℓ → (V.mem i H ↔ V.mem i (V.app m.f x))
  order : ∀ i z, V.mem i ℓ → V.mem z ℓ → (V.atPair H i z ↔ V.atPair (V.app m.f x) i z)
  next : readyStage V δ W H κ m.T (V.app m.f x)
  uncountable : ¬ ∃ u, V.Map u V.omega A ∧ V.Onto u V.omega A

theorem readyStage.step (c : readyStage V δ W H κ A x)
    (s : V.sub H (V.app W δ)) (m : localMove V δ W H κ ℓ θ R Y j A) : copiedTest m x := by
  obtain ⟨f,b,k,_⟩ := m.jumps c.critical
  have u := m.accepts s c.critical c.test c.bits
  have v := m.compares s c.critical c.test c.comparisons
  have l := (ord_mem m.issuer.h.1.1 m.issuer.ellδ).1 _ m.issuer.kell
  have h := m.after _ (m.step.1.2 _ c.critical).1 _ k
  exact ⟨f,b,k,u,v,⟨m.small,m.after,h,(m.step.1.2 _ c.test).1,
    fun _ a => u _ (l _ a),fun _ _ a e => v _ _ (l _ a) (l _ e)⟩,m.nonstationary c.critical⟩

theorem issuerRun.continueAt (t : issuerRun a' d R P' I') (s : moveSystem a' H κ θ d R)
    (h : V.sub H (V.app a'.H δ)) (c : readyStage V δ a'.H H κ A x)
    {n : a'.ext.obj} (w : a'.ext.mem n a'.ext.omega) (k : V.mem β δ) :
    ∃ i, a'.ext.mem i a'.ext.omega ∧ a'.ext.mem n i ∧
      ∃ ℓ R' Y j, ∃ m : localMove V δ a'.H H κ ℓ θ R' Y j A,
        V.mem β ℓ ∧ a'.ext.app a'.F (a'.ext.app I' i) = a'.emb.j m.issue.record ∧
        a'.ext.app P' (a'.ext.succ i) = a'.emb.j ℓ ∧ copiedTest m x := by
  obtain ⟨i,g',r,ℓ,R',Y',j',m,v,y,z⟩ :=
    t.fair s w k c.small c.trans ⟨_,c.critical⟩
  exact ⟨i,g',r,ℓ,R',Y',j',m,v,y,z,c.step h m⟩


end IU13B2.Dyadic.InternalTree.Loom
