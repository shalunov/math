import RiseLocalization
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


def HasValue (V : ZFCModel.{0}) (P L U x i p : V.obj) :=
  ∃ t, t = V.ordered x i ∧ Bank13B2.positive V P L U t p

def UniqueValue (V : ZFCModel.{0}) (P L U X x z : V.obj) :=
  ∃ i p, z = V.ordered i p ∧ HasValue V P L U x i p ∧
    ∀ y, V.mem y X → HasValue V P L U y i p → y = x

theorem unique_count (c : Count V A)
    (l : ∀ x, V.mem x X → ∃ i p, V.mem i V.omega ∧ V.mem p A ∧ HasValue V P L U x i p ∧
      ∀ y, V.mem y X → HasValue V P L U y i p → y = x) : Count V X := by
  obtain ⟨B,t⟩ := V.cartesian V.omega A
  obtain ⟨C,z⟩ := V.cartesian V.omega V.omega
  obtain ⟨_,r⟩ := V.relate X B (push P (push L (push U (V.env X)))) (fun e =>
    UniqueValue V (e 2) (e 3) (e 4) (e 5) (e 0) (e 1))
    (by unfold UniqueValue HasValue Bank13B2.positive; int16410)
  change V.Rel X B _ (UniqueValue V P L U X) at r
  refine trans (disjoint_codes r ?_ ?_) (trans (product_bound t z (refl_bound _ _) c) (V.omega_square z))
  · intro x a
    obtain ⟨i,p,b,d,e,f⟩ := l _ a
    exact ⟨_,(product_entry t _ _).mpr ⟨b,d⟩,_,_,rfl,e,f⟩
  rintro x y _ x₀ _ _ ⟨i,p,rfl,h,_⟩ ⟨_,_,e,_,w⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact w _ x₀ h

theorem positive_graph (M : Presentation O) (g : Generic O G)
    (k : V.Product X V.omega J) (t : DigitTable M J τ U)
    (x₀ : V.mem x X) (i₀ : V.mem i V.omega) :
    let e := checkInclusion M g
    (extension M g).atPair (g.name τ) (e.j x) (e.j i) ↔
      ∃ p ∈ G, HasValue V M.carrier M.edges U x i p := by
  intro e
  unfold Sets.atPair
  rw [←e.ordered]
  have a := digit_mem M t g ((product_entry k _ _).mpr ⟨x₀,i₀⟩)
  apply a.trans
  constructor
  · rintro ⟨p,y,h⟩
    have m := (M.valid _).mpr (g.valid _ y)
    exact ⟨p,y,_,rfl,m,p,m,h,(graph_order M).refl _ m⟩
  rintro ⟨p,y,_,rfl,_,z,_,h,b⟩
  exact ⟨_,g.weaker _ y _ ((M.edge _ _).mp b),h⟩

end IU13B2.Dyadic.InternalTree.Rise
