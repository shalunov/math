import IU13BGapSupplies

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

    (sp : Spine V A a d W t j)
local notation "Nₛ" => Cross.graph (cut_order it.orderOn ct)
variable (bk : ReadBack M (Cross.graph (cut_order it.orderOn ct)).carrier W t j A₁ U₁ f₁ ι α γ δ)
    (z : Generic Ω Z)

include nx in
theorem start_history (ci : Cut V P V.empty Q) (aq : V.mem Q A₁)
    {I' : (extension M z).obj} (hx : InducedBelow M z (Nₛ).carrier A₁ t f₁ γ V.empty I') :
    I' = (checkInclusion M z).j (V.app f₁ Q) := by
  let e := checkInclusion M z
  have sub : V.sub V.empty t := fun _ m => (V.laws.empty_spec _ m).elim
  apply (extension M z).laws.ext
  intro v
  rw [hx,e.members]
  constructor
  · rintro ⟨q,h,k,rfl⟩
    have mq := ((Nₛ).valid _).mp h.2.1
    have q₀ := (ci _).mpr ⟨((ct _).mp mq).1,k⟩
    exact ⟨_,(nx.data.collapse.graph.image aq).mpr ⟨q,h.1,q₀,rfl⟩,rfl⟩
  rintro ⟨l,m,rfl⟩
  obtain ⟨q,qa,qm,rfl⟩ := (nx.data.collapse.graph.image aq).mp m
  obtain ⟨qp,early'⟩ := (ci _).mp qm
  have mq := (Nₛ).valid q
  refine ⟨q,⟨qa,mq.mpr ((ct _).mpr ⟨qp,early_mono sub early'⟩),(pass_iff e).mpr ?_⟩,
    early',rfl⟩
  exact fun i u _ h => (V.laws.empty_spec _ (early' _ ⟨u,h⟩)).elim

end IU13B1.Gap
