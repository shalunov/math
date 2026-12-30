import B2MovingSeries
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

variable {C D' s' r' b' z' h' l' k' : V.obj}

variable {Q'' J' L' Y' M' : a'.ext.obj}

variable {A' B' U' n' : a'.ext.obj}

theorem variedSeries.read (r : variedSeries a' H θ C D X J d I' L' Q'' P' U')
    (h : a'.ext.mem n' a'.ext.omega) :
    ∃ β b κ A x k' ℓ R Y j, ∃ m : localMove V δ a'.H H κ ℓ θ R Y j A,
      V.mem β δ ∧ a'.ext.app Q'' n' = a'.emb.j β ∧
      a'.ext.app U' n' = a'.emb.j (clockCell V b κ A x) ∧
      V.mem κ C ∧ readyStage V δ a'.H H κ A x ∧
      V.mem k' C ∧ V.mem b k' ∧ V.mem β k' ∧ V.mem κ k' ∧ V.mem k' ℓ ∧
      copiedTest m x ∧ readyStage V δ a'.H H k' m.T (V.app m.f x) ∧
      a'.ext.app U' (a'.ext.succ n') = a'.emb.j (clockCell V ℓ k' m.T (V.app m.f x)) ∧
      a'.ext.app L' (a'.ext.app P' n') =
        a'.emb.j (movingLetter V ℓ (clockCell V ℓ k' m.T (V.app m.f x)) m.issue.record) ∧
      a'.ext.app (a'.emb.j d) (a'.ext.app L' (a'.ext.app P' n')) = a'.emb.j ℓ := by
  obtain ⟨u,v,t⟩ := (a'.emb.members _ _).mp (r.track.2 _ h).1
  obtain ⟨β,g',w⟩ := (a'.emb.members _ _).mp (r.requests.2 _ h).1
  have y := r.pair _ h
  rw [← t,← w,← a'.emb.ordered] at y
  obtain ⟨z,s,xz,b₀⟩ := r.pick.old r.policy g' v
  rw [← y] at s
  obtain ⟨b,k,A,x,k',ℓ,R',Y,j,m,rfl,e,l,p,i,q,mv,rfl,_⟩ := b₀.read r.policy.states v
  obtain ⟨_,_,_,_,eq,_,ki,a⟩ := (r.policy.states _).mp v
  obtain ⟨rfl,rfl,rfl,rfl⟩ := clockCell.unique eq
  have c := r.record _ h
  rw [s] at c
  refine ⟨β,b,k,A,x,k',ℓ,R',Y,j,m,g',w.symm,t.symm,ki,a,e,l,p,i,q,mv,
    mv.raise a.critical q,(readChild.eq (ι := a'.emb) _ _ _).mp c,s,?_⟩
  rw [s,lift_app a'.emb r.height.1 xz]
  exact congrArg a'.emb.j (r.height.2 _ _ m.issuer.ellδ xz)


end IU13B2.Dyadic.InternalTree.Loom
