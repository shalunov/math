import IU13BGapTrace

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


def DecidedAt (V : ZFCModel.{0}) (P L A q D i y : V.obj) :=
  ∃ x d, V.mem x P ∧ early V x i ∧ V.atPair L y x ∧ V.mem d D ∧ V.mem d A ∧
    ∀ z, V.mem z P → V.atPair L z q → V.atPair L z x → V.atPair L z d

def Prompt (V : ZFCModel.{0}) (P L A q D i : V.obj) :=
  ∀ y, V.mem y P → V.atPair L y q →
    ∃ r, V.mem r P ∧ V.atPair L r y ∧ DecidedAt V P L A q D i r

def Timely (V : ZFCModel.{0}) (P L A q t : V.obj) :=
  ∀ D, V.mem D A → DenseOn V P L D → ∃ i, V.mem i t ∧ Prompt V P L A q D i

theorem find_early (ordr : OrderOn V P L)
    (h : Prompt V P L A q D i) (g : Generic (internalOrder ordr) G) (h₀ : q ∈ G) :
    ∃ y ∈ G, DecidedAt V P L A q D i y := by
  obtain ⟨T,l⟩ := V.cut P (push P (push L (push A (push q (push D (V.env i))))))
    (fun s => DecidedAt V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 0))
    (by unfold DecidedAt early support; int16410)
  obtain ⟨x,m,k⟩ := g.ground T
  rcases k with yes|no
  · exact ⟨_,m,((l _).mp yes).2⟩
  obtain ⟨z,v,u,w⟩ := g.directed _ h₀ _ m
  obtain ⟨r,mr,le₀,d⟩ := h z (g.valid _ v) u.2.2
  exact (no r ((show Refines (internalOrder ordr) r z from ⟨mr,g.valid _ v,le₀⟩).trans w)
    ((l _).mpr ⟨mr,d⟩)).elim

end IU13B1.Gap
