import WeftFilterTest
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
variable {φ ψ θ ζ : Formula} {D₀ D₁ Γ π₀ Z J T₁ X₁ Y₁ : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets} {forms : List Formula}
theorem cut_hull (sys : System V P L T D₀ φ ψ) (itr : Iteration V Q L D₁ D₀)
    (M : Presentation O)
    (ζ : Formula) (Γ S τ : V.obj) (c : Count V S)
    (forms : List Formula) (params : List V.obj) :
    ∃ k χ H A U f b π d r v X Y Z, Universe V k χ H ∧
      Setup M H A U f S b π τ d r v X Y Z forms ∧ Rise.Ready V P L A ∧ BitGuard V ζ Q L Γ A ∧ Lifts V Q L A ∧
      ∀ x ∈ params, V.mem x A := by
  obtain ⟨pool,data⟩ := supplies V P
  obtain ⟨W₀,t⟩ := Cross.digits M V.omega τ
  obtain ⟨_,_,_,j⟩ := schedule V M.carrier M.edges W₀
  obtain ⟨B,w,u⟩ := Bank13B2.count_union c j.2.2.1
  let xs := [Q,P,V.omegaTwo,pool,M.carrier,M.edges,τ] ++ params
  obtain ⟨k,χ,H,h,i,_⟩ := universe_above V (dataSet V B xs)
  have x₀ := h.transitive _ i
  have incl (x) (q : x ∈ xs) := x₀ x ((data_iff _).mpr (.inr (.inr q)))
  have p₀ := incl P (by simp [xs])
  have proper := proper_rule sys h p₀ (incl V.omegaTwo (by simp [xs])) (incl pool (by simp [xs])) data
  have q₀ := incl Q (by simp [xs])
  have guards := proper.both ((bit_rule itr h q₀ ζ Γ).both (lift_sets h q₀ L))
  have membership := (tests h (incl M.carrier (by simp [xs])) M.edges).both (prefixes h)
  have base := (tuples h).both ((full V H h.transitive).both ((extensional h).both (elementary h forms)))
  obtain ⟨_,op,consequence⟩ := guards.both (membership.both base)
  obtain ⟨A,y,s,z,r⟩ := closure op x₀ (data_count xs w)
  obtain ⟨⟨a,g,lift⟩,⟨m,n⟩,u₀,u₁,u₂,u₃⟩ := consequence _ s r
  have k₀ : Hull V H A forms := ⟨s,z,y _ ((data_iff _).mpr (.inr (.inl rfl))),u₀,u₁,u₂,u₃⟩
  have p (x) (l : x ∈ xs) := y _ ((data_iff _).mpr (.inr (.inr l)))
  have sub : V.sub B A := fun _ m => y _ ((data_iff _).mpr (.inl m))
  obtain ⟨D,U,f,k'⟩ := Fragment.graph V A
  have eq := k'.total
  subst D
  obtain ⟨b,b₀,b₁⟩ := k₀.roster
  obtain ⟨π,d,r₀,v,o⟩ := reader M t j (fun _ l => sub _ ((u _).mpr (.inr l))) b₀ b₁
  obtain ⟨X,Y,Z,l⟩ := masks o.grid b₀ M.carrier M.edges S
  refine ⟨k,χ,H,A,U,f,b,π,d,r₀,v,X,Y,Z,h,?_,a z k₀.nat,g u₀ k₀.digits,lift,
    fun _ h => p _ (by simp [xs,h])⟩
  exact ⟨⟨k₀,k'⟩,p _ (by simp [xs]),p _ (by simp [xs]),p _ (by simp [xs]),
    fun _ v => sub _ ((u _).mpr (.inl v)),m,n,o,l⟩

end IU13B2.Dyadic.InternalTree.Loom
