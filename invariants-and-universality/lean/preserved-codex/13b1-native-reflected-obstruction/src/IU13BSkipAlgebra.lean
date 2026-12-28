import IU13BHDecOriginal

namespace IU13B1.Skipped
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

open IU13B1.Gap

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

open IU13B1.HullDecisions IU13B1.Motion
variable {A₀ : Stock V} {C' a' p' q' : V.obj}

theorem toSigma (h : SigmaC V S) : SigmaOn V (C V) S := by
  refine ⟨fun _ m => (V.laws.power_spec _ _).mp (h.1 _ m),
    h.2.1 _ ⟨fun _ => id,fun _ _ => ⟨_,V.laws.infinity.1.1,fun _ i _ => i⟩⟩,?_,?_⟩
  · intro E he
    obtain ⟨Y,e⟩ := V.cut (C V) (V.env E) (fun s => ¬V.mem (s 0) (s 1)) (by int16410)
    exact ⟨_,h.2.2.1 _ _ he e,e⟩
  intro f m
  have q : V.Map f V.omega (V.power (C V)) :=
    ⟨m.1,fun _ i => ⟨h.1 _ (m.2 _ i).1,(m.2 _ i).2⟩⟩
  obtain ⟨U,u⟩ := Rise.union_of q
  exact ⟨_,h.2.2.2.2 _ _ ⟨q,fun _ i => (m.2 _ i).1⟩ u,u⟩

theorem fromSigma (h : SigmaOn V (C V) B) (o : ∀ U, COpen V U → V.mem U B) :
    SigmaC V B := by
  refine ⟨fun _ e => (V.laws.power_spec _ _).mpr (h.sets _ e),o,?_,?_,?_⟩
  · intro D E i c
    obtain ⟨_,k,v⟩ := h.compl _ i
    exact V.laws.ext _ _ (fun x => (v x).trans (c x).symm) ▸ k
  · intro D E F i j k
    obtain ⟨_,m,p⟩ := Line.Dyad.inter_borel h i j
    exact V.laws.ext _ _ (fun x => (p x).trans (k x).symm) ▸ m
  intro f U a u
  obtain ⟨_,m,p⟩ := h.union f ⟨a.1.1,fun _ e => ⟨a.2 _ e,(a.1.2 _ e).2⟩⟩
  exact V.laws.ext _ _ (fun x => (p x).trans (u x).symm) ▸ m

theorem borel_equiv (t₀ : ∀ U, V.mem U t ↔ CantorOpen V U) (b₀ : Generated V (C V) t B) :
    V.mem A B ↔ BorelC V A := by
  exact ⟨fun e => ⟨b₀.sigma.sets _ e,fun _ h =>
    b₀.least _ (toSigma h) (fun _ m => h.2.1 _ ((t₀ _).mp m)) _ e⟩,
    fun h => h.2 _ (fromSigma b₀.sigma (fun _ m => b₀.opens _ ((t₀ _).mpr m)))⟩

end IU13B1.Skipped
