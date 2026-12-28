import IU13BPairMove

namespace IU13B1.PairedCuts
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

variable {B₁ D₀ g₁ h : V.obj}
variable (it : Iteration V P L T D₀)
    (oJ : V.Ordinal J) (sJ : V.sub J V.omegaTwo)
    (progress : Advances V P L A J) (ret : Retrieval V P L A)
    (pa : V.mem P A) (nw : V.Map w V.omega A)

def Entry (V : ZFCModel.{0}) (P L A J B x n i b F : V.obj) :=
  Rise.Record V x n i b F ∧ V.mem n V.omega ∧ V.sub F B ∧ Tile V P L A J i b F ∧ Prepared V P L A i b

theorem records (V : ZFCModel.{0}) (P L A J B : V.obj) :
    ∃ S, ∀ x, V.mem x S ↔ ∃ n i b F, Entry V P L A J B x n i b F := by
  obtain ⟨S,r⟩ := registry V P L A J B
  obtain ⟨S',d⟩ := V.cut S (push P (push L (V.env A)))
    (fun s => ∃ n i b F, Rise.Record V (s 0) n i b F ∧ Prepared V (s 1) (s 2) (s 3) i b) (by
      unfold Rise.Record
      repeat first | apply dPrepared | apply ZFCModel.D.some | apply ZFCModel.D.both | apply ZFCModel.D.orderedEq)
  refine ⟨S',?_⟩
  intro x
  rw [d,r]
  constructor
  · rintro ⟨⟨n,i,b,F,k,m,h,t⟩,_,_,_,_,j,u⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := record_uniq j k
    exact ⟨_,_,_,_,k,m,h,t,u⟩
  rintro ⟨n,i,b,F,k,m,h,t,u⟩
  exact ⟨⟨n,i,b,F,k,m,h,t⟩,n,i,b,F,k,u⟩

end IU13B1.PairedCuts
