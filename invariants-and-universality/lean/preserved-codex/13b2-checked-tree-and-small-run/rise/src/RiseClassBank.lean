import RiseProfileClass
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


def ClassBank (V : ZFCModel.{0}) (θ : Formula) (P L Γ H F K : V.obj) :=
  ∀ U, V.mem U K ↔ ∃ β Z, V.mem β V.omegaTwo ∧ ClassOf V θ P L Γ H F V.omega β Z U

theorem class_bank (V : ZFCModel.{0}) (θ : Formula) (P L Γ H F : V.obj) :
    ∃ K, ClassBank V θ P L Γ H F K := by
  obtain ⟨K,t⟩ := V.cut (V.power P)
    (push V.omegaTwo (push P (push L (push Γ (push H (push F (V.env V.omega)))))))
    (fun s => ∃ β Z, V.mem β (s 1) ∧ ClassOf V θ (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) β Z (s 0))
    (by apply D.some; apply D.some; apply D.both; apply D.atom; apply dClass)
  refine ⟨K,fun U => (t _).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨_,_,_,_,q⟩ := h
  exact (V.laws.power_spec _ _).mpr fun _ j => ((q _).mp j).1

theorem class_bound (hc : CH V) (k : ClassBank V θ₀ P L Γ H F K) : V.AtMost K V.omegaTwo := by
  obtain ⟨R,h⟩ := V.relate V.omegaTwo K
    (push P (push L (push Γ (push H (push F (V.env V.omega))))))
    (fun s => ∃ Z, ClassOf V θ₀ (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) Z (s 1))
    (by apply D.some; apply dClass)
  change V.Rel V.omegaTwo K R (fun β U => ∃ Z, ClassOf V θ₀ P L Γ H F V.omega β Z U) at h
  have b := V.laws.omegaTwo_spec
  apply cover_bound (r := R) ⟨b.1,.inr (omega_lt V)⟩ (V.refl_bound _)
  · intro U m
    obtain ⟨β,Z,i,c⟩ := (k _).mp m
    exact ⟨_,i,(h.2 _ _ i m).mpr ⟨Z,c⟩⟩
  intro β i A a
  obtain ⟨B,l,y⟩ := profile_bound hc i θ₀ P L Γ
  obtain ⟨_,z⟩ := V.relate A B
    (push P (push L (push Γ (push H (push F (push V.omega (V.env β)))))))
    (fun s => ClassOf V θ₀ (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 1) (s 0)) (by apply dClass)
  change V.Rel A B _ (fun U Z => ClassOf V θ₀ P L Γ H F V.omega β Z U) at z
  refine trans (disjoint_codes z ?_ ?_) (trans l (sub_bound (b.1.1.1 _ b.2.1)))
  · intro U m
    obtain ⟨j,w⟩ := (a _).mp m
    obtain ⟨Z,d⟩ := (h.2 _ _ i j).mp w
    obtain ⟨p,t⟩ := d.1
    obtain ⟨_,_,_,_,_,_,c,_,_,f,_,n,_,_,g⟩ := (d.2 _).mp t
    exact ⟨Z,y _ _ _ _ c f n g,d⟩
  intro U W _ _ _ _ e e'
  exact V.laws.ext U W fun _ => (e.2 _).trans (e'.2 _).symm

end IU13B2.Dyadic.InternalTree.Rise
