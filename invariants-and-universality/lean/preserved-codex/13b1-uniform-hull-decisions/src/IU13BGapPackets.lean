import IU13BGapVotes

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


variable {α γ δ ι η ρ' : V.obj}

variable (it : Iteration V P L T D) (ct : Cut V P t J)
    (nx : Next (Cross.graph (cut_order it.orderOn ct)) A U W D₁ t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)

include nx in
theorem short_packet (mp : V.mem p (Cross.graph (cut_order it.orderOn ct)).carrier)
    (ap : V.mem p A₁) : Hulls.Packet V A₁ t p := by
  obtain ⟨m,e⟩ := (ct _).mp (((Cross.graph (cut_order it.orderOn ct)).valid _).mp mp)
  have s := ((it.conditions _).mp m).1
  have c := count_graph s
  have h := nx.data.collapse.hull
  refine ⟨c,s.1,s.2.1,?_⟩
  intro x v l
  have row := h.elements _ ap c _ l
  have inner := h.elements _ row (Cross.pair_count V _ _) _
    ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have parts := h.elements _ inner (Cross.pair_count V _ _)
  exact ⟨e _ ⟨_,l⟩,parts _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),
    parts _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

end IU13B1.Gap
