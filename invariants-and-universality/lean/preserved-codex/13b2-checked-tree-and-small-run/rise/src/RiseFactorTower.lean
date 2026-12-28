import RiseFactorImages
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

def FactorTower {V E : ZFCModel.{0}} (j : Inclusion V E)
    (A : Stock V) {Z : Set V.obj} (z : Generic (tripleOrder A) Z) :=
  let b := factor_first z
  let c := factor_second z
  ∃ i : Inclusion (Ext b) E,
    (∀ x, i.j (ck b x) = j.j x) ∧
    (∀ x, i.j (b.name x) = interpret E (i.j (filterObj (pres V) b)) (j.j x)) ∧
    Visible j (i.j (filterObj (pres V) b)) (firstFilter V Z) ∧
    ∃ N, ∃ w : EdgeName A N,
      let P := secondPresentation A w b
      ∃ k : Inclusion (extension P c) E,
        (∀ x, k.j ((checkInclusion P c).j x) = i.j x) ∧
        (∀ x, k.j (c.name x) = interpret E (k.j (filterObj P c)) (i.j x)) ∧
        Visible i (k.j (filterObj P c)) (secondFilter z)

theorem factor_tower (A : Stock V) {Z : Set V.obj} (z : Generic (tripleOrder A) Z)
    (w : Visible e F' Z) : FactorTower e A z := by
  obtain ⟨H,t⟩ := first_image A z w
  let b := factor_first z
  obtain ⟨i,a,k,h⟩ := embed_extension (pres V) b t
  obtain ⟨G',g'⟩ := second_image A z w i k
  obtain ⟨N,d⟩ := edge_name A
  obtain ⟨j,u,v,y⟩ := embed_extension (secondPresentation A d b) (factor_second z) g'
  exact ⟨i,k,h.symm ▸ a,h.symm ▸ t,N,d,j,v,y.symm ▸ u,y.symm ▸ g'⟩

theorem active_tower (s : Cross.Stage V P L T D₀ Q R a) (m : Mounted s X Y U S)
    (M : Presentation (internalOrder s.it.orderOn)) (g : Generic (internalOrder s.it.orderOn) G)
    (j : Inclusion (s.world g) (extension M g))
    (e : ∀ x, j.j ((s.before g).name x) =
      interpret (extension M g) (j.j (filterObj s.site (s.before g))) ((checkInclusion M g).j x))
    (A : Stock (s.world g)) :
    ∃ z : Generic (tripleOrder A) (s.active g A), FactorTower j A z := by
  obtain ⟨_,_,_,_,_,z,_⟩ := m.evaluated g A
  obtain ⟨_,w⟩ := image_slots s M g j e A
  exact ⟨z,factor_tower A z w⟩

end IU13B2.Dyadic.InternalTree.Rise
