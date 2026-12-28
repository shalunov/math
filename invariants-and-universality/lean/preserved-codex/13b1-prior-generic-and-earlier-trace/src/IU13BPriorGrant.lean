import IU13BPriorRead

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


def Grants (V : ZFCModel.{0}) (L R i p t : V.obj) :=
  ∃ r j, j = V.ordered i t ∧ V.atPair L p r ∧ V.atPair R j r

def DecidesAt (V : ZFCModel.{0}) (P L Y R i D : V.obj) :=
  ∀ p, V.mem p D ↔ V.mem p P ∧
    ((∃ t, V.mem t Y ∧ Grants V L R i p t) ∨
      ∀ q, V.atPair L q p → ∀ t, V.mem t Y → ¬Grants V L R i q t)

theorem dense_pick (V : ZFCModel.{0}) (P L Y R i : V.obj) :
    ∃ D, V.mem D (V.power P) ∧ DecidesAt V P L Y R i D := by
  obtain ⟨D,m⟩ := V.cut P (push L (push Y (push R (V.env i))))
    (fun s => (∃ t, V.mem t (s 2) ∧ Grants V (s 1) (s 3) (s 4) (s 0) t) ∨
      ∀ q, V.atPair (s 1) q (s 0) → ∀ t, V.mem t (s 2) →
        ¬Grants V (s 1) (s 3) (s 4) q t)
    (by unfold Grants; int16410)
  exact ⟨D,(V.laws.power_spec _ _).mpr fun _ b => ((m _).mp b).1,m⟩

theorem dense_list (V : ZFCModel.{0}) (P L X Y R : V.obj) :
    ∃ d, V.Map d X (V.power P) ∧ ∀ i, V.mem i X → DecidesAt V P L Y R i (V.app d i) := by
  obtain ⟨T,t⟩ := V.relate X (V.power P) (push P (push L (push Y (V.env R))))
    (fun s => DecidesAt V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold DecidesAt Grants; int16410)
  change V.Rel X (V.power P) T (DecidesAt V P L Y R) at t
  exact select t fun i _ => dense_pick V P L Y R i

theorem DecidesAt.dense (M : Presentation Ω) (a : DecidesAt V M.carrier M.edges Y R i D) :
    DenseOn V M.carrier M.edges D := by
  refine ⟨fun _ h => ((a _).mp h).1,?_⟩
  intro p y
  by_cases c : ∃ q, V.atPair M.edges q p ∧ ∃ t, V.mem t Y ∧ Grants V M.edges R i q t
  · obtain ⟨q,b,r⟩ := c
    exact ⟨q,(a _).mpr ⟨(M.valid _).mpr ((M.edge _ _).mp b).1,.inl r⟩,b⟩
  exact ⟨p,(a _).mpr ⟨y,.inr fun _ b _ l k => c ⟨_,b,_,l,k⟩⟩,(Cross.graph_order M).refl _ y⟩

end IU13B1.Prior
