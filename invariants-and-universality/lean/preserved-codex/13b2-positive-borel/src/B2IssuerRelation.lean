import B2HeightCatch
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

def issueRule (V : ZFCModel.{0}) (δ W H κ θ d R : V.obj) :=
  ∀ i x, V.mem i δ → V.mem x (V.app W δ) →
    (V.atPair R i x ↔ V.mem i (V.app d x) ∧ ∃ A, issuesAt V δ W H κ θ A x)

theorem issueRule.exists (r : Inaccessible V δ) (v : levels V δ W) (h : V.sub H (V.app W δ))
    (k : V.mem κ δ) (w : V.mem V.omega κ) (t : V.Ordinal θ) (e : V.mem δ θ)
    (m : lengthRead V δ (V.app W δ) d) :
    ∃ R, issueRule V δ W H κ θ d R := by
  obtain ⟨R,g'⟩ := V.relate δ (V.app W δ)
    (push d (push (V.app W δ) (push V.omega (push δ (push H (push κ (V.env θ)))))))
    (fun s => (∃ z, V.atPair (s 2) (s 1) z ∧ V.mem (s 0) z) ∧
      ∃ A, V.mem A (s 3) ∧ V.isTrans A ∧ (∃ y, V.mem y A) ∧
        moveCode V (s 4) (s 5) (s 6) (s 7) (s 8) A (s 1))
    (by
      unfold Sets.isTrans
      repeat first | apply moveCode.definable | apply ZFCModel.D.some |
        apply ZFCModel.D.both | apply ZFCModel.D.atPair | apply ZFCModel.D.atom |
        apply ZFCModel.D.every | apply ZFCModel.D.imp)
  change V.Rel δ (V.app W δ) R (fun i x => (∃ z, V.atPair d x z ∧ V.mem i z) ∧
    ∃ A, V.mem A (V.app W δ) ∧ V.isTrans A ∧ (∃ y, V.mem y A) ∧
      moveCode V V.omega δ H κ θ A x) at g'
  refine ⟨R,fun i x u b => (g'.2 _ _ u b).trans ⟨?_,?_⟩⟩
  · rintro ⟨⟨z,j',l⟩,A,a,p,n,c⟩
    exact ⟨by rwa [map_at m.1 j'],A,(moveCode.exact r v h k w t e a p n b).mp c⟩
  rintro ⟨z,A,l,S',Y',j',a,p⟩
  have ax := a.issuer.ax
  have n := a.issuer.a0
  exact ⟨⟨_,(m.1.2 _ b).2,z⟩,A,ax,a.before,n,
    (moveCode.exact r v h k w t e ax a.before n b).mpr ⟨l,S',Y',j',a,p⟩⟩

theorem issueRule.lift (p : issueRule V δ W H κ θ d R) (m : lengthRead V δ (V.app W δ) d)
    (ι : Inclusion V N₀) {b x : N₀.obj}
    (l : N₀.mem b (ι.j δ)) (u : N₀.mem x (ι.j (V.app W δ))) :
    N₀.atPair (ι.j R) b x ↔ N₀.mem b (N₀.app (ι.j d) x) ∧
      ∃ A z, x = ι.j z ∧ issuesAt V δ W H κ θ A z := by
  obtain ⟨i,k,rfl⟩ := (ι.members _ _).mp l
  obtain ⟨z,r,rfl⟩ := (ι.members _ _).mp u
  rw [ι.graph,p _ _ k r,lift_app ι m.1 r,ι.mem]
  refine ⟨?_,?_⟩
  · rintro ⟨b',A,h⟩
    exact ⟨b',A,z,rfl,h⟩
  rintro ⟨b',A,y,s,h⟩
  obtain rfl := ι.inj _ _ s
  exact ⟨b',A,h⟩


end IU13B2.Dyadic.InternalTree.Loom
