import B2ForcedSide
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

def crossLoss (M : Presentation O) (g : Generic O S) (δ : (extension M g).obj) :=
  let E := extension M g
  ∃ X π f k R N,
    (∀ r, E.mem r X → ∃ x y, E.mem x (C E) ∧ E.mem y (C E) ∧ r = E.ordered x y) ∧
    vertical E X ∧ closedTests E X ∧ ¬planeBorel E X ∧ mountedSigns E X ∧ Grid E π ∧
    finalPair M g X π f k R N ∧
    ∃ ξ P Q ζ T U, projectionWitness (levyPresentation E δ) R ξ P Q ∧
      projectionWitness (levyPresentation E δ) N ζ T U ∧
      ((noTable E R ∧ ∀ a : actualAlphabet E δ, sideBlocked a.emb ξ P Q) ∨
       (noTable E N ∧ ∀ a : actualAlphabet E δ, sideBlocked a.emb ζ T U))

theorem projectionWitness.forced_side
    (p : projectionWitness (levyPresentation V δ) R γ T U) (f : ¬won V R)
    (a : actualAlphabet V δ) : sideBlocked a.emb γ T U :=
  exactProjections.obstruction (ι := a.emb) (p.2 a.gen).1 f

theorem crossed_alternative [Countable V.obj] {φ ψ : Formula}
    (sys : Construction.System V P L U D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) S)
    (h : allLiteralTails V) (j : silverHolds (extension M g) (silverEvery sharpEMTheta))
    (δ : (extension M g).obj) : pairedResult (extension M g) ∨ crossLoss M g δ := by
  let E := extension M g
  have : Countable E.obj := extension_countable M g
  by_cases r : closedBT E
  · exact .inl ⟨r.in_one_model,r.printedTests⟩
  right
  by_contra n
  apply r
  intro X a e u
  by_contra no
  obtain ⟨π,d⟩ := grid_exists E
  have p := closedTests.project sys hc M g u e
  obtain ⟨f,k,R,N,q⟩ := finalPair.obtain_pair M g h d p
  obtain ⟨i,l,_,_⟩ := q.projected d p
  apply n
  refine ⟨X,π,f,k,R,N,a,e,u,no,p,d,q,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q₀⟩ := q
  obtain ⟨ξ,P₁,Q₁,ζ,P₂,Q₂,p₁,p₂⟩ := jointPlayers.both_new j (levyPresentation E δ) d e u p q₀.1
  refine ⟨ξ,P₁,Q₁,ζ,P₂,Q₂,p₁,p₂,?_⟩
  by_cases v : won E R
  · have y : ¬won E N := fun z => no (q₀.graph d (dyadic_agreement sys hc M g) a e u ⟨v,z⟩)
    exact .inr ⟨l.no_table y,p₂.forced_side y⟩
  exact .inl ⟨i.no_table v,p₁.forced_side v⟩

end IU13B2.Dyadic.InternalTree.Loom
