import RelayPlaneAlternative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

open IU13B1.Large

theorem game_consistency (φ₀ : SilverLanguage.Formula (Fin 2))
    (h : IU16410.Consistent (fun V => (∃ δ, Woodin V δ) ∧ silverHolds V (silverEvery φ₀))) :
    ∃ V : ZFCModel.{0}, Countable V.obj ∧ silverHolds V (silverEvery φ₀) ∧
      ∃ δ, Woodin V δ ∧ (∃ b, V.mem b δ ∧ V.AtMost (pres V).carrier b) ∧
      ∃ G, ∃ z : Generic (first V) G,
        let W := Ext z
        Woodin W (ck z δ) ∧ CH W ∧ Countable W.obj ∧
        ∃ P L T D φ ψ, ∃ sys : System W P L T D φ ψ, GroundResults sys ∧
          ∃ X, ∃ w : DenseOn W P L X,
            let N := Cross.graph (restricted_order sys.iter.orderOn w)
            let M := Cross.graph sys.iter.orderOn
            W.AtMost N.carrier W.omegaTwo ∧ (∃ b, W.mem b (ck z δ) ∧ W.AtMost N.carrier b) ∧
            ∃ I, ∃ m : Generic (internalOrder (restricted_order sys.iter.orderOn w)) I,
              ∃ g : Generic (internalOrder sys.iter.orderOn) (Up W P L I),
                let E := extension M g
                let l := checkInclusion M g
                segment W (Up W P L I) X = I ∧ SameExtension N m M g ∧
                Woodin E (l.j (ck z δ)) ∧ E.mem E.omegaTwo (l.j (ck z δ)) ∧
                Countable E.obj ∧ FinalResults sys M g ∧
                (∀ A, closedTests E A → vertical E A → deltaTwoPair E A ∧
                  (∀ π, Grid E π → ∀ u v β, ¬ hardPair E π A u v β) ∧
                  ((∀ z, E.mem z A → ∃ x y, E.mem x (C E) ∧ E.mem y (C E) ∧ z = E.ordered x y) →
                    planeBorel E A ∨ undeterminedComparison E A)) ∧
                (deltaGames E → closedBT E ∧ binaryBT E) ∧
                ∃ H, (∀ y, E.mem y H ↔ ∃ p ∈ I, l.j p = y) ∧
                  readAll (pres V) φ₀ E (fun x => l.j (ck z x)) (l.j (filterObj (pres V) z)) H
                    (l.j N.carrier) (l.j N.edges) := by
  obtain ⟨V,c,b,δ,w,p,G,z,y,r₁,o,P,L,T,D,φ,ψ,sys,s,X,d,q,u,I,m,g,j,e,a,h',t,f,b₁,v⟩ :=
    rank_consistency φ₀ h
  have : Countable (Ext z).obj := o
  refine ⟨V,c,b,δ,w,p,G,z,y,r₁,o,P,L,T,D,φ,ψ,sys,s,X,d,q,u,I,m,g,j,e,a,h',t,f,
    ?_,fun r => by
      have d₀ := comparisonGame.conclusion sys (Cross.graph _) g r₁ f.2.2.2.2.1 r
      exact ⟨d₀,d₀.binary⟩,v⟩
  intro A m₀ v₀
  have signs := closedTests.project sys r₁ (Cross.graph _) g m₀ v₀
  refine ⟨(b₁ _ m₀ v₀).1,(b₁ _ m₀ v₀).2,fun u => or_iff_not_imp_left.mpr ?_⟩
  exact comparisonGame.obstruction f.2.2.2.2.1 m₀ v₀ signs u

end IU13B2.Dyadic.InternalTree.Loom
