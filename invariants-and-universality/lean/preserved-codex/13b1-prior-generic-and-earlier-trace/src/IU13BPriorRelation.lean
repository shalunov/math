import IU13BPriorCheckMap

namespace IU13B1.Prior
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


def Report (V : ZFCModel.{0}) (J Q L U E X R : V.obj) :=
  ∀ τ r p, V.mem τ X → V.mem r J → V.mem p J →
    (V.atPair R (V.ordered τ r) p ↔ Tells V Q L U E τ r p)

theorem report (V : ZFCModel.{0}) (J Q L U E X : V.obj) :
    ∃ R, Report V J Q L U E X R := by
  obtain ⟨K,k'⟩ := V.cartesian X J
  obtain ⟨R,h⟩ := V.relate K J (push Q (push L (push U (V.env E))))
    (fun s => ∃ τ r, s 0 = V.ordered τ r ∧ Tells V (s 2) (s 3) (s 4) (s 5) τ r (s 1))
    (by apply IU16410.ZFCModel.D.some; apply IU16410.ZFCModel.D.some
        apply IU16410.ZFCModel.D.both
        · int16410
        exact tellsD V 7 8 9 10 1 0 3)
  change V.Rel K J R (fun z p => ∃ τ r, z = V.ordered τ r ∧ Tells V Q L U E τ r p) at h
  refine ⟨R,?_⟩
  intro τ r p i j l
  refine (h.2 _ _ ((product_entry k' _ _).mpr ⟨i,j⟩) l).trans ?_
  constructor
  · rintro ⟨x,y,e,w⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact w
  exact fun w => ⟨_,_,rfl,w⟩

end IU13B1.Prior
