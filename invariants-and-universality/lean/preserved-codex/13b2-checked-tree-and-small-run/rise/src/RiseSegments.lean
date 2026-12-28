import RiseEmbedding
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

theorem segment_object (M : Presentation O) (g : Generic O G) (Q : V.obj) :
    ∃ F, Visible (checkInclusion M g) F (segment V G Q) ∧
      ∀ t, (extension M g).mem t F ↔ (extension M g).mem t (filterObj M g) ∧
        (extension M g).mem t ((checkInclusion M g).j Q) := by
  let E := extension M g
  let v := checkInclusion M g
  obtain ⟨F,f⟩ := E.cut (filterObj M g) (E.env (v.j Q)) (fun s => E.mem (s 0) (s 1)) (by int16410)
  refine ⟨F,?_,f⟩
  intro p
  apply (f p).trans
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨z,m,rfl⟩ := (filter_mem M g _).mp h
    exact ⟨z,⟨m,(v.mem _ _).mp k⟩,rfl⟩
  rintro ⟨z,⟨h,k⟩,rfl⟩
  exact ⟨(filter_mem M g _).mpr ⟨_,h,rfl⟩,(v.mem _ _).mpr k⟩

theorem segment_inclusion (M : Presentation O) (g : Generic O G) {O' : IU11121.Forcing.Order V.toSets}
    (N : Presentation O') (h : Generic O' (segment V G Q)) :
    ∃ j : Inclusion (extension N h) (extension M g),
      (∀ x, j.j ((checkInclusion N h).j x) = (checkInclusion M g).j x) ∧
      (∀ t, (extension M g).mem t (j.j (filterObj N h)) ↔ (extension M g).mem t (filterObj M g) ∧
        (extension M g).mem t ((checkInclusion M g).j Q)) ∧
      ∀ x, j.j (h.name x) =
        interpret (extension M g) (j.j (filterObj N h)) ((checkInclusion M g).j x) := by
  obtain ⟨F,w,k⟩ := segment_object M g Q
  obtain ⟨j,a,b,c⟩ := embed_extension N h w
  exact ⟨j,b,c.symm ▸ k,c.symm ▸ a⟩

end IU13B2.Dyadic.InternalTree.Rise
