import IU13BGapBackThrough

namespace IU13B1.Gap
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

open IU13B1.Prior


def Denies (V : ZFCModel.{0}) (P L S p q : V.obj) :=
  ∀ r, V.mem r P → V.atPair L r q → ¬V.atPair S p r

def Decision (V : ZFCModel.{0}) (P L S W p D : V.obj) :=
  ∀ q, V.mem q D ↔ V.mem q P ∧ (V.atPair S p q ∨
    (Denies V P L S p q ∧ ∃ i x, V.mem i W ∧ Bank13B2.Prefix V p i x ∧ Denies V P L S x q))

theorem decisions (V : ZFCModel.{0}) (P L S W A : V.obj) :
    ∃ f, V.Map f A (V.power P) ∧ ∀ p, V.mem p A → Decision V P L S W p (V.app f p) := by
  obtain ⟨T,h⟩ := V.relate A (V.power P) (push P (push L (push S (V.env W))))
    (fun s => Decision V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold Decision Denies Bank13B2.Prefix; int16410)
  change V.Rel A (V.power P) T (Decision V P L S W) at h
  apply select h
  intro p _
  obtain ⟨D,d⟩ := V.cut P (push P (push L (push S (push W (V.env p)))))
    (fun s => V.atPair (s 3) (s 5) (s 0) ∨
      (Denies V (s 1) (s 2) (s 3) (s 5) (s 0) ∧
        ∃ i x, V.mem i (s 4) ∧ Bank13B2.Prefix V (s 5) i x ∧ Denies V (s 1) (s 2) (s 3) x (s 0)))
    (by unfold Denies Bank13B2.Prefix; int16410)
  exact ⟨_,(V.laws.power_spec _ _).mpr (fun _ r => ((d _).mp r).1),d⟩

theorem refuses (ordr : OrderOn V P L) (g : Generic (internalOrder ordr) G)
    (no : ¬∃ q ∈ G, V.atPair S p q) :
    ∃ q ∈ G, Denies V P L S p q := by
  obtain ⟨B,h⟩ := V.cut P (push S (V.env p)) (fun s => V.atPair (s 1) (s 2) (s 0)) (by int16410)
  obtain ⟨q,m,k⟩ := g.ground B
  refine ⟨q,m,?_⟩
  rcases k with l|l
  · exact (no ⟨q,m,((h _).mp l).2⟩).elim
  exact fun r y z u => l r ⟨y,g.valid _ m,z⟩ ((h _).mpr ⟨y,u⟩)

end IU13B1.Gap
