import RiseFew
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

theorem read_array (M : Presentation O) (g : Generic O G) (X : V.obj)
    {f : (extension M g).obj}
    (l : (extension M g).Map f ((checkInclusion M g).j X) (C (extension M g))) :
    ∃ U, ∀ x i, V.mem x X → V.mem i V.omega →
      (Bank13B2.read V G U (V.ordered x i) ↔
        (extension M g).mem ((checkInclusion M g).j i)
          ((extension M g).app f ((checkInclusion M g).j x))) := by
  let E := extension M g
  let e := checkInclusion M g
  obtain ⟨Y,y⟩ := V.cartesian X V.omega
  obtain ⟨A,h⟩ := E.cut (e.j Y) (E.env f)
    (fun s => ∃ u i r, s 0 = E.ordered u i ∧ E.atPair (s 1) u r ∧ E.mem i r) (by int16410)
  obtain ⟨τ,rfl⟩ := as_name g A
  obtain ⟨U,t⟩ := Cross.digits M Y τ
  refine ⟨U,?_⟩
  intro x i x₀ i₀
  have u := (product_entry y _ _).mpr ⟨x₀,i₀⟩
  have w := (l.2 _ ((e.mem _ _).mpr x₀)).2
  apply (digit_mem M t g u).symm.trans
  change E.mem (e.j (V.ordered x i)) (g.name τ) ↔ _
  rw [h]
  constructor
  · rintro ⟨_,_,_,_,k,z,b⟩
    change e.j (V.ordered x i) = _ at k
    rw [e.ordered] at k
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) k
    rw [map_at l z]
    exact b
  intro b
  exact ⟨(e.mem _ _).mpr u,_,_,_,e.ordered _ _,w,b⟩

end IU13B2.Dyadic.InternalTree.Rise
