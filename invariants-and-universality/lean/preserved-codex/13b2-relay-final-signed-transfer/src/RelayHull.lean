import RelayPrefix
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

theorem comparison_hull (sys : System V P L T D₀ φ ψ) (S : V.obj)
    (c : Count V S) (fs l : List Formula) (params : List V.obj) :
    ∃ k χ H A U f, Universe V k χ H ∧ ComparisonHull V P L H A U f (ownDense :: fs) l ∧
      Rise.Ready V P L A ∧ candidateOrders V P L T D₀ A U f ∧ V.mem V.omegaTwo A ∧
      V.sub S A ∧ ∀ x ∈ params, V.mem x A := by
  obtain ⟨pool,data⟩ := Rise.supplies V P
  let xs := [P,L,T,D₀,V.omegaTwo,pool] ++ params
  obtain ⟨k,χ,H,h,i,_⟩ := universe_above V (dataSet V S xs)
  have x₀ := h.transitive _ i
  have incl (x) (q : x ∈ xs) := x₀ x ((data_iff _).mpr (.inr (.inr q)))
  have p₀ := incl P (by simp [xs])
  have proper := proper_rule sys h p₀ (incl V.omegaTwo (by simp [xs])) (incl pool (by simp [xs])) data
  have req := (prefix_requests h l).both (carry_cuts h p₀ (incl L (by simp [xs])))
  have base := (tuples h).both ((full V H h.transitive).both
    ((extensional h).both (elementary h (ownDense :: fs))))
  obtain ⟨_,op,consequence⟩ := proper.both (req.both base)
  obtain ⟨A,y,s,z,r⟩ := closure op x₀ (data_count xs c)
  obtain ⟨a,⟨q,w⟩,u₀,u₁,u₂,u₃⟩ := consequence _ s r
  have k₀ : Hull V H A (ownDense :: fs) :=
    ⟨s,z,y _ ((data_iff _).mpr (.inr (.inl rfl))),u₀,u₁,u₂,u₃⟩
  have p (x) (m : x ∈ xs) := y _ ((data_iff _).mpr (.inr (.inr m)))
  obtain ⟨D,U,f,k'⟩ := Fragment.graph V A
  have eq := k'.total
  subst D
  have b : Collapse V H A U f (ownDense :: fs) := ⟨k₀,k'⟩
  have n := p V.omegaTwo (by simp [xs])
  have e := p L (by simp [xs])
  have g := a z k₀.nat
  exact ⟨k,χ,H,A,U,f,h,⟨b,w,q,by simp,e⟩,g,
    compare_orders b sys.iter h.transitive g.2.2.2.2.2.1 (by simp) n g.2.1
      (p T (by simp [xs])) (p D₀ (by simp [xs])) e,n,
      fun _ j => y _ ((data_iff _).mpr (.inl j)),fun _ m => p _ (by simp [xs,m])⟩

end IU13B2.Dyadic.InternalTree.Loom
