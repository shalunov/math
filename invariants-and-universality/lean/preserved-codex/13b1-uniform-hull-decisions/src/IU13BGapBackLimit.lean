import IU13BGapBackCuts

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

variable {P' L' : V.obj} (ordr : OrderOn V P' L')
    (bk : ReadBack (Cross.graph ordr) (Cross.graph (cut_order it.orderOn ct)).carrier W t j A₁ U₁ f₁ ι α γ δ)
    (proj : Projections V P' L')
    (top : V.mem d V.omegaTwo)
local notation "Mₗ" => Cross.graph ordr

include nx sp bk proj top in
theorem back_limit (lim : NoLast V t)
    (hp : V.mem p (Nₛ).carrier) (pa : V.mem p A₁)
    (z : Generic (internalOrder ordr) Z) :
    z.mem ((checkInclusion Mₗ z).j (V.app f₁ p)) (z.name δ) ↔
      ∀ i, V.mem i W → ∀ Q, ∀ ci : Cut V P' i Q, ∀ q, Bank13B2.Prefix V p (V.app j i) q →
        let N := Cross.graph (cut_order ordr ci)
        ∃ ξ θ, ReadBack N (Nₛ).carrier W t j A₁ U₁ f₁ ι α ξ θ ∧
          ∃ z' : Generic (internalOrder (cut_order ordr ci)) (segment V Z Q),
          z'.mem ((checkInclusion N z').j (V.app f₁ q)) (z'.name θ) := by
  rw [member_back bk nx.data.collapse z pa,all_prefixes it ct nx sp z hp pa lim]
  constructor
  · intro h i iw Q ci q pq N
    obtain ⟨ξ,θ,r,test⟩ := back_cuts it ct nx sp ordr bk proj top iw ci
    obtain ⟨z',v⟩ := test z
    have aq := (restricted_back it ct nx sp hp pa (sp.onto.1.2 _ iw).1 pq).2
    exact ⟨ξ,θ,r,z',(member_back r nx.data.collapse z' aq).mpr
      ((v q (prefix_early pq)).mpr (h _ iw _ pq))⟩
  intro h i iw q pq
  obtain ⟨Q,ci⟩ := cut_exists V P' i
  obtain ⟨ξ,θ,r,z',e⟩ := h _ iw Q ci q pq
  have kt := (sp.onto.1.2 _ iw).1
  have ot := ord_mem V.laws.omegaOne_spec.1.1 sp.short
  have od := ord_mem V.laws.omegaTwo_spec.1.1 top
  have aq := (restricted_back it ct nx sp hp pa kt pq).2
  exact (back_segment ordr bk nx.data.collapse ci (ord_mem od ((sp.coords _).mp iw).2.1)
    ot (ord_mem ot kt) (ot.1 _ kt) (inverse_before sp bk.rev iw) z z' rfl r.slots
    (prefix_early pq)).mp ((member_back r nx.data.collapse z' aq).mp e)

end IU13B1.Gap
