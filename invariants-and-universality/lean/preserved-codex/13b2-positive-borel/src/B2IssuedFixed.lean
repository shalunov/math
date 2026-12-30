import B2IssuedOrdinals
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

theorem fixed_on_covered (t : V.isTrans T) (m : Elementary V T Y b) (u : V.isTrans ℓ)
    (cover : ∀ x, V.mem x ℓ → ∃ y, V.mem y T ∧ V.app b y = x) :
    ∀ x, V.mem x ℓ → V.mem x T ∧ V.app b x = x := by
  obtain ⟨N,n⟩ := V.cut ℓ (push T (V.env b))
    (fun s => ∃ y, V.mem y (s 1) ∧ V.atPair (s 2) y (s 0) ∧ y ≠ s 0)
    (by sets16410)
  change ∀ x, V.mem x N ↔ V.mem x ℓ ∧ ∃ y, V.mem y T ∧ V.atPair b y x ∧ y ≠ x at n
  have ok (x) (w : V.mem x ℓ) (p : ¬ V.mem x N) : V.mem x T ∧ V.app b x = x := by
    obtain ⟨y,v,h⟩ := cover _ w
    have g := (m.1.2 _ v).2
    rw [h] at g
    have z : y = x := Classical.byContradiction (fun ne => p ((n _).mpr ⟨w,y,v,g,ne⟩))
    subst y
    exact ⟨v,h⟩
  intro x w
  apply ok _ w
  intro r
  obtain ⟨a,v,l⟩ := V.laws.foundation _ (nonempty_set r)
  obtain ⟨p,c,q,d,h⟩ := (n _).mp v
  have below (z) (g : V.mem z a) := ok z (u _ p _ g) (l z g)
  have e := map_at m.1 d
  apply h
  apply V.laws.ext
  intro z
  constructor
  · intro g
    have zt := t _ q _ g
    have j' := (m.mem_iff zt q).mpr g
    rw [e] at j'
    have y := below _ j'
    have r' := m.2.1 _ _ y.1 zt y.2
    exact r' ▸ j'
  intro g
  have y := below _ g
  apply (m.mem_iff y.1 q).mp
  rwa [y.2,e]

theorem localMove.long_factor (m : localMove V δ W H κ ℓ θ R Y j A)
    (sub : V.sub κ A) :
    ∃ b, Elementary V m.T (V.app j A) b ∧
      (∀ x, V.mem x ℓ → V.mem x m.T ∧ V.app b x = x) ∧
      ∀ x, V.mem x A → V.app b (V.app m.f x) = V.app j x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,o,c⟩ := actual_aligned_chosen m.issuer
    m.before m.after m.step.1 m.edge
  obtain ⟨b,p,h,v⟩ := issuer_ordinals m.issuer o c sub
  exact ⟨b,p,fixed_on_covered m.after p (ord_mem m.issuer.h.1.1 m.issuer.ellδ).1 h,v⟩


end IU13B2.Dyadic.InternalTree.Loom
