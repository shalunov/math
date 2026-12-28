import RelayFragment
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

def selectedChecks (V : ZFCModel.{0}) (P L H A U f : V.obj)
    (fs l : List Formula) :=
  ComparisonHull V P L H A U f fs (fragmentList ++ l) ∧ keepsChecks V H A ∧ splitData V A

theorem prefix_selection (sys : System V P L T D₀ φ ψ) (M : Presentation O)
    (ζ : Formula) (Γ S τ : V.obj) (c : Count V S)
    (fs l : List Formula) (params : List V.obj) :
    ∃ k χ H A U f b π d r v X Y Z, Universe V k χ H ∧
      Setup M H A U f S b π τ d r v X Y Z (ownDense :: fs) ∧
      selectedChecks V P L H A U f (ownDense :: fs) l ∧
      Rise.Ready V P L A ∧ BitGuard V ζ P L Γ A ∧ candidateOrders V P L T D₀ A U f ∧
      V.mem V.omegaTwo A ∧ ∀ x ∈ params, V.mem x A := by
  obtain ⟨pool,data⟩ := Rise.supplies V P
  obtain ⟨W₀,t⟩ := Cross.digits M V.omega τ
  obtain ⟨_,_,_,j⟩ := schedule V M.carrier M.edges W₀
  obtain ⟨B,w,u⟩ := Bank13B2.count_union c j.2.2.1
  obtain ⟨d₀,d₁,d₂⟩ := V.split_omega
  let xs := [P,L,T,D₀,V.omegaTwo,pool,M.carrier,M.edges,τ,d₀,d₁] ++ params
  obtain ⟨k,χ,H,h,i,_⟩ := universe_above V (dataSet V B xs)
  have x₀ := h.transitive _ i
  have incl (x) (q : x ∈ xs) := x₀ x ((data_iff _).mpr (.inr (.inr q)))
  have p₀ := incl P (by simp [xs])
  have proper := proper_rule sys h p₀ (incl V.omegaTwo (by simp [xs])) (incl pool (by simp [xs])) data
  have req := (prefix_requests h (fragmentList ++ l)).both
    ((carry_cuts h p₀ (incl L (by simp [xs]))).both (check_requests h))
  have control := proper.both (bit_rule sys.iter h p₀ ζ Γ)
  have base := (tuples h).both ((full V H h.transitive).both
    ((extensional h).both (elementary h (ownDense :: fs))))
  have membership := (Reading.tests h (incl M.carrier (by simp [xs])) M.edges).both (prefixes h)
  obtain ⟨_,op,consequence⟩ := (req.both control).both (membership.both base)
  obtain ⟨A,y,s,z,r⟩ := closure op x₀ (data_count xs w)
  obtain ⟨⟨⟨q,cuts,names⟩,a,g⟩,⟨m,n⟩,u₀,u₁,u₂,u₃⟩ := consequence _ s r
  have k₀ : Hull V H A (ownDense :: fs) :=
    ⟨s,z,y _ ((data_iff _).mpr (.inr (.inl rfl))),u₀,u₁,u₂,u₃⟩
  have p (x) (l : x ∈ xs) := y _ ((data_iff _).mpr (.inr (.inr l)))
  have sub : V.sub B A := fun _ m => y _ ((data_iff _).mpr (.inl m))
  obtain ⟨D,U,f,k'⟩ := Fragment.graph V A
  have eq := k'.total
  subst D
  have cl : Collapse V H A U f (ownDense :: fs) := ⟨k₀,k'⟩
  obtain ⟨b,b₀,b₁⟩ := k₀.roster
  obtain ⟨π,d,r₀,v,o⟩ := reader M t j (fun _ l => sub _ ((u _).mpr (.inr l))) b₀ b₁
  obtain ⟨X,Y,Z,l₀⟩ := masks o.grid b₀ M.carrier M.edges S
  have pos := p V.omegaTwo (by simp [xs])
  have old := p L (by simp [xs])
  have ord := compare_orders cl sys.iter h.transitive n (by simp) pos (p P (by simp [xs]))
    (p T (by simp [xs])) (p D₀ (by simp [xs])) old
  refine ⟨k,χ,H,A,U,f,b,π,d,r₀,v,X,Y,Z,h,?_,⟨⟨cl,cuts,q,by simp,old⟩,names,
    d₀,d₁,p d₀ (by simp [xs]),p d₁ (by simp [xs]),d₂⟩,a z k₀.nat,g u₀ k₀.digits,ord,pos,
    fun _ h => p _ (by simp [xs,h])⟩
  exact ⟨cl,p _ (by simp [xs]),p _ (by simp [xs]),p _ (by simp [xs]),
    fun _ v => sub _ ((u _).mpr (.inl v)),m,n,o,l₀⟩

end IU13B2.Dyadic.InternalTree.Loom
