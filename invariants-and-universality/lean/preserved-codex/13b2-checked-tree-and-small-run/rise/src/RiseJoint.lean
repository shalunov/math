import RiseSheetMatch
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

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

theorem joint (sys : System V P L T D₀ φ₀ ψ₀) (j : V.mem J V.omegaTwo) (k : Cut V P J Q)
    (c : Charts V θ₀ P L T D₀ Γ) (d : Validates V θ₀ P L Γ H F)
    (s : SheetCode V θ₀ P L Γ H F V.omega Q U J T₁ p α K)
    (t : SheetCode V θ₀ P L Γ H F V.omega Q U J T₁ p β K) :
    ∃ b, V.mem b Q ∧ V.atPair L b p ∧ ForcesSame V Q L U V.omega α β b := by
  obtain ⟨Z,X,Y,_,A,f,n,_,rfl,rfl,rfl,_,_,s,_,w,x,y⟩ := s
  obtain ⟨_,_,_,_,B,g,m,_,rfl,e,rfl,_,_,t,jb,_,x',y'⟩ := t
  obtain ⟨rfl,u⟩ := ordered_inj (M := V) e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) u
  obtain ⟨a,a₀,a₁,a₂,mp,z,_,ev,i,c₀⟩ := s
  obtain ⟨b,b₀,b₁,b₂,l,_,_,_,_,c₁⟩ := t
  have on' : V.Onto f V.omega A := by
    intro x y
    obtain ⟨z,r⟩ := z _ y
    exact ⟨_,(pair_domain mp r).1,map_at mp r⟩
  obtain ⟨rfl,h⟩ := reflected_profile sys.iter mp l on' c₀ c₁
  obtain ⟨a',bits⟩ := d A a a₀ a₁ a₂
  obtain ⟨v,e⟩ := (k _).mp i
  obtain ⟨r,rp,ma⟩ := master sys a' v (pair_domain mp ev).2
  have l' := a'.2.2.2.2.2.2.2.1
  have w' := twin sys c l' bits ma mp l (d B b b₀ b₁ b₂).1.2.2.1 h
    (ord_mem V.laws.omegaTwo_spec.1.1 (next_coord j)) (V.laws.omegaTwo_spec.1.1.1 _ (next_coord j))
  obtain ⟨r',pr⟩ := prefix_exists V r J
  exact ⟨_,(k _).mpr ⟨prefix_condition sys.iter ma.1 (ord_mem V.laws.omegaTwo_spec.1.1 j) pr,prefix_early pr⟩,
    compress sys.iter j ma.1 pr v e rp,sheet_match sys.iter j k ma l' l h jb w' pr w x x' y y'⟩

end IU13B2.Dyadic.InternalTree.Rise
