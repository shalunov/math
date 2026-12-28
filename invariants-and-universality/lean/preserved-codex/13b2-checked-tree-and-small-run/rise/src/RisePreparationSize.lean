import RiseDenseTruth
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

variable {A' : Stock V} {B' : V.Map f (C V) (C V)}


theorem preparation_bound (V : ZFCModel.{0}) :
    V.AtMost (pres V).carrier (V.power (V.power (V.power (C V)))) := by
  apply sub_bound
  intro p m
  have h : Valid V p := ((pres V).valid _).mp m
  apply (V.laws.power_spec _ _).mpr
  intro z l
  obtain ⟨x,y,x₀,y₀,rfl⟩ := h.1 _ l
  apply (V.laws.power_spec _ _).mpr
  intro t i
  apply (V.laws.power_spec _ _).mpr
  intro w j
  rcases (V.laws.pair_spec _ _ _).mp i with rfl|rfl
  · exact ((V.laws.pair_spec _ _ _).mp j).elim (fun e => e.symm ▸ x₀) (fun e => e.symm ▸ x₀)
  exact ((V.laws.pair_spec _ _ _).mp j).elim (fun e => e.symm ▸ x₀) (fun e => e.symm ▸ y₀)

theorem preparation_small (i : V.mem V.omega δ)
    (strong : ∀ a, V.mem a δ → ∃ b, V.mem b δ ∧ V.AtMost (V.power a) b) :
    ∃ b, V.mem b δ ∧ V.AtMost (pres V).carrier b := by
  obtain ⟨_,j,l⟩ := strong _ i
  obtain ⟨_,k,u⟩ := strong _ j
  obtain ⟨_,m,v⟩ := strong _ k
  obtain ⟨_,n,w⟩ := strong _ m
  exact ⟨_,n,trans (preparation_bound V)
    (trans (power_mono (trans (power_mono (trans (power_mono l) u)) v)) w)⟩

theorem dense_small (sys : System V P L T D₀ φ₀ ψ₀) (hc : CH V)
    (i : V.mem V.omegaTwo δ) :
    ∃ X, ∃ d : DenseOn V P L X, let N := Cross.graph (restricted_order sys.iter.orderOn d)
      (∃ b, V.mem b δ ∧ V.AtMost N.carrier b) ∧
      ∀ {I} (h : Generic (internalOrder (restricted_order sys.iter.orderOn d)) I),
        ∃ g : Generic (internalOrder sys.iter.orderOn) (Up V P L I),
          segment V (Up V P L I) X = I ∧ SameExtension N h (Cross.graph sys.iter.orderOn) g := by
  obtain ⟨_,d,t,_,w⟩ := small_presentation sys hc
  exact ⟨_,d,⟨_,i,t⟩,w⟩

end IU13B2.Dyadic.InternalTree.Rise
