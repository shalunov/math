import RiseSource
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

theorem stamp_unique (sys : System V P L T D₀ φ₀ ψ₀) (c : Charts V θ₀ P L T D₀ Γ)
    (d : Validates V θ₀ P L Γ H F) (u : V.sub U P) (v : anti V P L U)
    (β₀ : V.mem β V.omegaTwo) (δ₀ : V.mem δ V.omegaTwo) (βδ : V.sub β δ)
    (s : Stamp V θ₀ P L Γ H F V.omega U β Z p A f n)
    (t : Stamp V θ₀ P L Γ H F V.omega U β Z q B g k)
    (gap : ∀ x, support V p x → V.mem x δ → V.mem x β)
    (early' : early V q δ) : p = q := by
  obtain ⟨a,a₀,a₁,a₂,m,w,_,e,i,j⟩ := s
  obtain ⟨b,b₀,b₁,b₂,l,_,_,e',i',j'⟩ := t
  have on' : V.Onto f V.omega A := by
    intro x y
    obtain ⟨z,r⟩ := w _ y
    exact ⟨_,(pair_domain m r).1,map_at m r⟩
  obtain ⟨rfl,h⟩ := reflected_profile sys.iter m l on' j j'
  obtain ⟨a',bits⟩ := d A a a₀ a₁ a₂
  obtain ⟨r,k',ma⟩ := master sys a' (u _ i) (pair_domain m e).2
  have l' := a'.2.2.2.2.2.2.2.1
  have w' := twin sys c l' bits ma m l (d B b b₀ b₁ b₂).1.2.2.1 h
    (ord_mem V.laws.omegaTwo_spec.1.1 β₀) (V.laws.omegaTwo_spec.1.1.1 _ β₀)
  exact v _ _ i i' (interlock sys.iter β₀ δ₀ βδ w' ⟨_,e,e'⟩ (u _ i) (u _ i') ma.1 k' early' gap)

theorem narrow (sys : System V P L T D₀ φ₀ ψ₀) (h : CH V)
    (c : Charts V θ₀ P L T D₀ Γ) (d : Validates V θ₀ P L Γ H F)
    (u : V.sub U P) (v : anti V P L U)
    (ω : V.mem V.omega H) (s : V.sub P H) (r : Rule V H F) :
    ∃ δ, V.mem δ V.omegaTwo ∧ ∀ p, V.mem p U → early V p δ := by
  obtain ⟨δ,i,y,t⟩ := closure_ordinal h θ₀ P L Γ H F U
  have o := ord_mem V.laws.omegaTwo_spec.1.1 i
  refine ⟨δ,i,?_⟩
  intro p m
  obtain ⟨A,f,n,a,k,l,b,w,onto,n₀,e⟩ := select_hull ω (s _ (u _ m)) r
  obtain ⟨β,j,z⟩ := close_root i y k
  obtain ⟨Z,g⟩ := draw θ₀ P L Γ β n w
  have a' : Stamp V θ₀ P L Γ H F V.omega U β Z p A f n := by
    refine ⟨a,k,l,b,w,?_,n₀,e,m,g⟩
    intro x x₀
    obtain ⟨_,v,rfl⟩ := onto _ x₀
    exact ⟨_,(w.2 _ v).2⟩
  obtain ⟨α,α₀,h'⟩ := first_copy k a'
  have bound := t _ j _ _ α₀ h'
  obtain ⟨q,B,g',n',b',sub⟩ := h'.1
  have early' : early V q δ := by
    obtain ⟨a₁,c',o',r',m',_,_,l',q₀,_⟩ := b'
    have dom := (d B a₁ c' o' r').1.2.2.1
    intro x e'
    exact o.1 _ bound _ (sub _ (dom _ _ (u _ q₀) (pair_domain m' l').2 e')
      (((whole sys.iter _).mp (u _ q₀)).2 _ e'))
  have eq := stamp_unique sys c d u v (V.laws.omegaTwo_spec.1.1.1 _ i _ j) i (o.1 _ j)
    a' b' (fun _ k' => z _ ((d A a k l b).1.2.2.1 _ _ (u _ m) (pair_domain w e).2 k')) early'
  exact eq.symm ▸ early'

end IU13B2.Dyadic.InternalTree.Rise
