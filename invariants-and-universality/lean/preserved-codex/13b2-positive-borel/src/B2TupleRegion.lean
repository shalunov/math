import B2TupleDecision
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

def tupleDefect (M : Presentation O) (π J I K L b p W B i κ χ U C₀ S₀ γ T ξ : V.obj) :=
  ∃ q r s n m F f z t D, IU11121.Forcing.Refines O q p ∧ bitFork M q b r s ∧
    V.mem n V.omega ∧ V.mem m V.omega ∧ V.Product V.omega m F ∧ V.Map f n F ∧
    risingTuple V m χ z ∧ risingTuple V m χ t ∧ sameType V U C₀ S₀ B i m κ z t ∧
    V.mem r U ∧ V.mem s U ∧ V.mem f U ∧
    (∃ α β u v, decisionCodes M π J I K L b W B i r f α β u v) ∧
    (∃ α β u v, decisionCodes M π J I K L b W B i s f α β u v) ∧
    tupleRegion M γ T (oldLabel M V.empty) b r s n m f χ ξ D ∧ V.mem z D ∧ ¬V.mem t D

theorem testSeparation.region [Countable V.obj]
    (h : testSeparation M π J I K L b p W B i κ χ U C₀ S₀ γ T ξ) :
    tupleDefect M π J I K L b p W B i κ χ U C₀ S₀ γ T ξ := by
  obtain ⟨q,r,s,n,m,F,f,z,t,w,v,_,d,l,a',b',c,g₀,u,u',w₀,v₀,t₀,t₁,z₀,j₁,j₂,j₃,
    k₁,k₂,_,_,_,pos,neg,_⟩ := h
  obtain ⟨D,e⟩ := tupleRegion.make M γ T (oldLabel M V.empty) b r s χ ξ g₀ c
  exact ⟨q,r,s,n,m,F,f,z,t,D,d,l,a',b',c,g₀,u,u',z₀,j₁,j₂,j₃,k₁,k₂,e,
    (e _ u.1 _ w₀ t₀).mpr pos,mt (e _ u'.1 _ v₀ t₁).mp neg⟩

def regionFailure (M : Presentation O) (γ T U d e K L X : V.obj) (S : Set V.obj) :=
  ∃ p ∈ S, ∃ b F J H I W B i κ χ j Y O₀ C₀ E₀ S₀ w τ A D P Q ξ,
    V.mem b X ∧ forcesGap M γ T U (oldLabel M V.empty) b p ∧
    fullSystem V d F e J K ∧ fullSystem V d H e I L ∧ silverAt V sharpEMTheta B w ∧
    silverContext M d J I K L b W B i κ χ j Y O₀ C₀ E₀ S₀ (sharpEMWordPoint V B w) ∧
    stripLetters V κ τ A D ∧ rankTree V d τ κ K J A D P ∧ rankTree V d τ κ L I A D Q ∧
    V.Product V.omega χ ξ ∧
    (tupleDefect M d J I K L b p W B i κ χ Y C₀ S₀ τ P ξ ∨
      tupleDefect M d J I K L b p W B i κ χ Y C₀ S₀ τ Q ξ)

theorem signedFork.region [Countable V.obj] (h : signedFork M γ T U d e K L X S) :
    regionFailure M γ T U d e K L X S := by
  obtain ⟨p,c,b,F,J,H,I,W,B,i,κ,χ,j,Y,O₀,C₀,E₀,S₀,w,τ,A,D,P,Q,ξ,
    a,v,x',y₀,k,z,l,t,u,g₀,d₀⟩ := h
  exact ⟨p,c,b,F,J,H,I,W,B,i,κ,χ,j,Y,O₀,C₀,E₀,S₀,w,τ,A,D,P,Q,ξ,a,v,x',y₀,k,z,l,t,u,g₀,
    d₀.imp (fun e' => e'.separates.region) (fun e' => e'.separates.region)⟩


end IU13B2.Dyadic.InternalTree.Loom
