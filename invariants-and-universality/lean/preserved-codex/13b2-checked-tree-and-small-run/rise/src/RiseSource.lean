import RiseWitness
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

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

def Validates (V : ZFCModel.{0}) (θ : Formula) (P L Γ H F : V.obj) :=
  ∀ A, V.sub A H → Count V A → V.mem V.omega A → Closed V H F A →
    Ready V P L A ∧ BitGuard V θ P L Γ A

theorem validation (sys : System V P L T D₀ φ₀ ψ₀) (θ : Formula) (Γ : V.obj) :
    ∃ H F, V.mem V.omega H ∧ V.sub P H ∧ Rule V H F ∧ Validates V θ P L Γ H F := by
  obtain ⟨Y,s⟩ := supplies V P
  let xs := [P,V.omegaTwo,Y]
  obtain ⟨_,_,_,z,k,ω⟩ := universe_above V (dataSet V V.empty xs)
  have e (x) (i : x ∈ xs) := z.transitive _ k _ ((data_iff xs).mpr (.inr (.inr i)))
  have p := e P (by simp [xs])
  have b := proper_rule sys z p (e _ (by simp [xs])) (e _ (by simp [xs])) s
  obtain ⟨F,h,d⟩ := b.both (((tuples z).both (full _ _ z.transitive)).both (bit_rule sys.iter z p θ Γ))
  refine ⟨_,_,ω,z.transitive _ p,h,?_⟩
  intro A i c n l
  obtain ⟨j,⟨t,u⟩,r⟩ := d A i l
  exact ⟨j c n,r t (u _ n (refl_bound _ _))⟩

theorem select_hull (ω : V.mem V.omega H) (i : V.mem p H) (r : Rule V H F) :
    ∃ A f n, V.sub A H ∧ Count V A ∧ V.mem V.omega A ∧ Closed V H F A ∧
      V.Map f V.omega A ∧ V.Onto f V.omega A ∧ V.mem n V.omega ∧ V.atPair f n p := by
  obtain ⟨A,e,s,c,d⟩ := closure r
    (show V.sub (V.pair p V.omega) H from fun _ h =>
      ((V.laws.pair_spec _ _ _).mp h).elim (fun x => x.symm ▸ i) (fun x => x.symm ▸ ω))
    (Cross.pair_count V _ _)
  have n := e _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨f,m,u⟩ := onto_of_small c ⟨_,n⟩
  obtain ⟨j,k,l⟩ := u _ (e _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)))
  exact ⟨_,_,j,s,c,n,d,m,u,k,l ▸ (m.2 _ k).2⟩

theorem stamp_for (ω : V.mem V.omega H) (s : V.sub P H) (r : Rule V H F)
    (θ : Formula) (L Γ β : V.obj) (u : V.sub U P) (i : V.mem p U) :
    ∃ Z A f n, Stamp V θ P L Γ H F V.omega U β Z p A f n := by
  obtain ⟨_,_,n₀,m,c,n,d,b,y,j,k⟩ := select_hull ω (s _ (u _ i)) r
  obtain ⟨_,h⟩ := draw θ P L Γ β n₀ b
  refine ⟨_,_,_,_,m,c,n,d,b,?_,j,k,i,h⟩
  intro x w
  obtain ⟨_,e,rfl⟩ := y _ w
  exact ⟨_,(b.2 _ e).2⟩

end IU13B2.Dyadic.InternalTree.Rise
