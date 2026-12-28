import RiseDomainRule
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}


open Reading
theorem prepare_full (sys : Construction.System V P L T D₀ φ₀ ψ₀)
    (M : Presentation O) (a τ : V.obj) (c : Count V a) (l : List Formula)
    (params : List V.obj) :
    ∃ k χ H A U f b π d r v X Y Z, Universe V k χ H ∧
      Setup M H A U f a b π τ d r v X Y Z l ∧ Ready V P L A ∧ ∀ x ∈ params, V.mem x A := by
  obtain ⟨Y,d⟩ := supplies V P
  obtain ⟨T,u⟩ := Cross.digits M V.omega τ
  obtain ⟨_,_,_,s⟩ := schedule V M.carrier M.edges T
  obtain ⟨S,j,e⟩ := Bank13B2.count_union c s.2.2.1
  let J₀ := V.omegaTwo :: P :: Y :: M.carrier :: M.edges :: τ :: a :: params
  obtain ⟨k,χ,H,h,q,_⟩ := universe_above V (dataSet V S J₀)
  have sub := h.transitive _ q
  have p (x) (i : x ∈ J₀) := sub _ ((data_iff J₀).mpr (.inr (.inr i)))
  have base := (tuples h).both ((full V H h.transitive).both
    ((extensional h).both (elementary h l)))
  have guards := indexed_rules sys h (p P (by simp [J₀])) (p Y (by simp [J₀])) d
  have checks := (tests h (p M.carrier (by simp [J₀])) M.edges).both (prefixes h)
  have o := p V.omegaTwo (by simp [J₀])
  have domain := (domain_rule sys.iter h o).both (adjacent_rules h o)
  have p₀ := p P (by simp [J₀])
  have dense := (lift_sets h p₀ L).both (retrieval h p₀ L)
  obtain ⟨_,m,k₀⟩ := (base.both (guards.both checks)).both (domain.both dense)
  obtain ⟨A,t,i,z,w⟩ := closure m sub (data_count J₀ j)
  obtain ⟨⟨⟨l₀,l₁,l₂,l₃⟩,guard,t₀,t₁⟩,⟨dom,a₀,a₁⟩,ca,cb⟩ := k₀ _ i w
  have hull : Hull V H A l := ⟨i,z,t _ ((data_iff _).mpr (.inr (.inl rfl))),l₀,l₁,l₂,l₃⟩
  have inc (x) (i : x ∈ J₀) := t _ ((data_iff J₀).mpr (.inr (.inr i)))
  have all : V.sub S A := fun _ r => t _ ((data_iff _).mpr (.inl r))
  obtain ⟨B,U,F,o⟩ := Fragment.graph V A
  have eq := o.total
  subst B
  obtain ⟨b,b₀,b₁⟩ := hull.roster
  obtain ⟨_,_,_,_,y⟩ := reader M u s (fun _ r => all _ ((e _).mpr (.inr r))) b₀ b₁
  obtain ⟨_,_,_,n⟩ := masks y.grid b₀ M.carrier M.edges a
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,⟨⟨hull,o⟩,inc _ (by simp [J₀]),inc _ (by simp [J₀]),
    inc _ (by simp [J₀]),fun _ r => all _ ((e _).mpr (.inl r)),t₀,t₁,y,n⟩,
    ⟨hull.digits _ V.laws.infinity.1.1,inc _ (by simp [J₀]),dom l₁,a₀,a₁,t₁,
    guard ⟨z,hull.nat,l₀⟩,ca,cb l₀,b,b₀,b₁⟩,fun _ r => inc _ (by simp [J₀,r])⟩

end IU13B2.Dyadic.InternalTree.Rise
