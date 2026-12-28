import RiseEarlier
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

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

variable {K' E' : ZFCModel.{0}} {ι' : Inclusion V K'} {ν' : Inclusion V E'} {j' : Inclusion K' E'}

def Listed {V K E : ZFCModel.{0}} (v : Inclusion V E) (j : Inclusion K E) (a : V.obj) (D : E.obj) :=
  ∀ x y, K.mem x (C K) → K.mem y (C K) → ∃ b i n, V.mem b a ∧ V.mem i V.omegaOne ∧ V.mem n V.omegaOne ∧
    E.atPair (E.app D (v.j b)) (v.j i) (j.j x) ∧ E.atPair (E.app D (v.j b)) (v.j n) (j.j y)

theorem joint_list (sys : System V P L T D₀ φ₀ ψ₀) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (r : CutsAt V P R) (t : V.Product V.omega P Y)
    (a₀ : V.mem a V.omegaTwo) (cf : V.Cofinality V.omegaOne a) (c : Cut V P a Q)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (h : Generic (internalOrder (cut_order sys.iter.orderOn c)) (segment V G Q))
    (j : Inclusion (extension N h) (extension M g))
    (k : ∀ z, j.j ((checkInclusion N h).j z) = (checkInclusion M g).j z)
    {D : (extension M g).obj}
    (m : StageList (extension M g) ((checkInclusion M g).j (V.power Y))
      ((checkInclusion M g).j R) (filterObj M g) D) : Listed (checkInclusion M g) j a D := by
  let v := checkInclusion M g
  let E := extension M g
  intro x y p q
  obtain ⟨b,i,z⟩ := earlier sys M g r t a₀ cf c N h j k p
  obtain ⟨b',i',z'⟩ := earlier sys M g r t a₀ cf c N h j k q
  have o := ord_mem V.laws.omegaTwo_spec.1.1 a₀
  have r' : ∃ d, V.mem d a ∧ V.sub b d ∧ V.sub b' d := by
    rcases o.2.2 _ _ i i' with rfl|u|u
    · exact ⟨_,i,refl _,refl _⟩
    · exact ⟨_,i',o.2.1 _ i' _ u,refl _⟩
    exact ⟨_,i,refl _,o.2.1 _ i _ u⟩
  obtain ⟨d,u,b₀,b₁⟩ := r'
  have w : E.mem (v.j d) E.omegaTwo :=
    full_omega_two sys hc M g ▸ (v.mem _ _).mpr (V.laws.omegaTwo_spec.1.1.1 _ a₀ _ u)
  obtain ⟨_,n,l⟩ := ((m _ w).2 _ (old_real j p)).mp (z _ u b₀)
  obtain ⟨_,n',l'⟩ := ((m _ w).2 _ (old_real j q)).mp (z' _ u b₁)
  rw [←full_omega_one sys M g] at n n'
  obtain ⟨_,e,rfl⟩ := (v.members _ _).mp n
  obtain ⟨_,e',rfl⟩ := (v.members _ _).mp n'
  exact ⟨_,_,_,u,e,e',l,l'⟩

end IU13B2.Dyadic.InternalTree.Rise
