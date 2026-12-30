import B2MovingChoice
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

theorem variedSeries.exceeds (r : variedSeries a' H θ C D X J d I' L' Q'' P' U')
    (h : V.mem β δ) :
    ∃ n b κ A x k' ℓ R Y j, ∃ m : localMove V δ a'.H H κ ℓ θ R Y j A,
      a'.ext.mem n a'.ext.omega ∧ a'.ext.app U' n = a'.emb.j (clockCell V b κ A x) ∧
      V.mem β k' ∧ V.mem b k' ∧ V.mem κ k' ∧ V.mem k' ℓ ∧ copiedTest m x ∧
      readyStage V δ a'.H H k' m.T (V.app m.f x) ∧
      a'.ext.app U' (a'.ext.succ n) = a'.emb.j (clockCell V ℓ k' m.T (V.app m.f x)) ∧
      a'.ext.app a'.F (a'.ext.app I' (a'.ext.app P' n)) =
        a'.emb.j (movingLetter V ℓ (clockCell V ℓ k' m.T (V.app m.f x)) m.issue.record) := by
  obtain ⟨n,t,u⟩ := r.covers β h
  obtain ⟨b',b,k,A,x,l',ℓ,R,Y,j,m,_,e,g,_,_,_,w,y,q,i,o,p,a,s,_⟩ := r.read t
  obtain rfl := a'.emb.inj _ _ (e.symm.trans u)
  exact ⟨n,b,k,A,x,l',ℓ,R,Y,j,m,t,g,y,w,q,i,o,p,a,((r.pick.least _
    (r.positions.2 _ t).1).2.1).symm.trans s⟩

theorem actualAlphabet.varied (a : actualAlphabet V δ) (w : Woodin V δ) :
    ∃ d, ∀ H, V.sub H (V.app a.H δ) → ∀ θ, V.Ordinal θ → V.mem δ θ →
      ∃ C D X J I L Q P U N, variedSeries a H θ C D X J d I L Q P U ∧
        choiceRun a.ext (a.emb.j J) a.F P N (a.emb.j d) ∧
        ∀ n, a.ext.mem n a.ext.omega → a.ext.app a.F (a.ext.app N n) =
          a.ext.app L (a.ext.app P n) := by
  obtain ⟨d,s⟩ := lengthRead.exists (V.app a.H δ) w.1.2.1
  refine ⟨d,?_⟩
  intro H t θ o b
  obtain ⟨C,r⟩ := issuerFamily.make a w t o b
  obtain ⟨D,X,J,p⟩ := r.policy
  obtain ⟨I,L,m⟩ := p.pick
  obtain ⟨Q,P,U,v⟩ := p.sequence m s
  obtain ⟨N,h,e⟩ := v.least
  exact ⟨C,D,X,J,I,L,Q,P,U,N,v,h,e⟩


end IU13B2.Dyadic.InternalTree.Loom
