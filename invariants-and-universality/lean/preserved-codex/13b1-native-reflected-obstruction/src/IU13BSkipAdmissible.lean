import IU13BSkipRoot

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

open IU13B.ModelBT.Wadge.Rank
variable {A₂ B₂ C₂ D₂ X₂ Y₂ t₂ U₂ P₂ L₂ T₂ : W'.obj} {e : Inclusion V W'}

variable {g : V.obj}


def Inputs (V : ZFCModel.{0}) (π x y z r : V.obj) :=
  ∀ n, V.mem n V.omega →
    (V.mem n x ↔ Bit V π r V.empty n) ∧ (V.mem n y ↔ Bit V π r V.one n) ∧
    (V.mem n z ↔ Bit V π r V.two n)

def DisplayAt (V : ZFCModel.{0}) (π e t u x y a r n : V.obj) :=
  (V.mem n x ↔ Bit V π r e n) ∧ (V.mem n y ↔ Bit V π r t n) ∧
    (V.atPair a n e ↔ Bit V π r u n)

def Refute (V : ZFCModel.{0}) (o π e t u A c f x y a b : V.obj) :=
  ∃ r w n, Candidate.Split V o e π b r w ∧ V.mem n o ∧
    ¬ (Columns.Test V A c f e r w n ∧ DisplayAt V π e t u x y a r n)

theorem dRefute (V : ZFCModel.{0}) (o π e t u A c f x y a b : Nat) :
    V.D (fun s => Refute V (s o) (s π) (s e) (s t) (s u) (s A) (s c) (s f) (s x) (s y) (s a) (s b)) := by
  unfold Refute DisplayAt Bit Address
  repeat first | apply Candidate.dSplit | apply Columns.dTest | apply ZFCModel.D.orderedEq |
    apply ZFCModel.D.both | apply ZFCModel.D.some | apply ZFCModel.D.iff |
    apply ZFCModel.D.atom | apply ZFCModel.D.neg | apply ZFCModel.D.atPair

theorem read_grid (m : Grid V π) (z : Address V π i n k) :
    Bit V π r i n ↔ V.mem k r := by
  constructor
  · rintro ⟨a,h,u⟩
    obtain ⟨_,_,p,_⟩ := m
    exact (map_at p (address_iff.mp u)).symm.trans (map_at p (address_iff.mp z)) ▸ h
  exact fun h => ⟨_,h,z⟩

theorem display_iff (ma : V.Map a V.omega V.omega)
    (l : ∀ n, V.mem n V.omega → (V.mem n z ↔ V.app a n = V.empty)) :
    Inputs V π x y z r ↔ ∀ n, V.mem n V.omega → DisplayAt V π V.empty V.one V.two x y a r n := by
  unfold Inputs DisplayAt
  refine forall_congr' fun n => imp_congr_right fun i => and_congr Iff.rfl
    (and_congr Iff.rfl (iff_congr ((l n i).trans ?_) Iff.rfl))
  exact ⟨fun e => e ▸ (ma.2 _ i).2,fun h => map_at ma h⟩

end IU13B1.Skipped
