import IU13BGapClosed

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

theorem cut_generic (o : OrderOn V P L) (pro : Projections V P L)
    (k₀ : V.mem i V.omegaTwo) (c' : Cut V P i Q)
    (z : Generic (internalOrder o) Z) :
    Generic (internalOrder (cut_order o c')) (segment V Z Q) :=
  (meeting_iff (cut_order o c')).mpr (Bank13B2.project pro k₀ c' ((meeting_iff o).mp z))

include nx sp bk proj top in
theorem back_cuts (iw : V.mem i W)
    (ci : Cut V P' i Q) :
    let M' := Cross.graph (cut_order ordr ci)
    let k := V.app j i
    ∃ ξ θ, ReadBack M' (Nₛ).carrier W t j A₁ U₁ f₁ ι α ξ θ ∧
      ∀ {Z}, ∀ z : Generic (internalOrder ordr) Z,
        ∃ z' : Generic (internalOrder (cut_order ordr ci)) (segment V Z Q),
          ∀ q, early V q k →
            (q ∈ Rows M' z' (Nₛ).carrier A₁ t ξ ↔ q ∈ Rows Mₗ z (Nₛ).carrier A₁ t γ) := by
  intro N k
  have ot := ord_mem V.laws.omegaOne_spec.1.1 sp.short
  have im := V.laws.omegaTwo_spec.1.1.1 _ top _ ((sp.coords _).mp iw).2.1
  have kt := (sp.onto.1.2 _ iw).1
  obtain ⟨ξ,h⟩ := name_chart N ot bk.prod (Nₛ).carrier t f₁ ι
  obtain ⟨θ,l⟩ := select_name N (Nₛ).carrier t U₁ f₁ ξ
  refine ⟨ξ,θ,⟨bk.rev,bk.prod,h,l⟩,?_⟩
  intro Z z
  exact ⟨cut_generic ordr proj im ci z, fun _ ep =>
    back_segment ordr bk nx.data.collapse ci (ord_mem V.laws.omegaTwo_spec.1.1 im)
      ot (ord_mem ot kt) (ot.1 _ kt) (inverse_before sp bk.rev iw) z (cut_generic ordr proj im ci z) rfl h ep⟩

end IU13B1.Gap
