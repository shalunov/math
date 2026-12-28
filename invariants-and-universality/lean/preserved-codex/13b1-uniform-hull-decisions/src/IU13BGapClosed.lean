import IU13BGapPackets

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

include nx sp in
theorem restricted_back (hp : V.mem p (Nₛ).carrier) (pa : V.mem p A₁)
    (kt : V.mem k t) (pr : Bank13B2.Prefix V p k q) :
    V.mem q (Nₛ).carrier ∧ V.mem q A₁ := by
  have o := V.laws.omegaTwo_spec.1.1
  have v := o.1 _ V.laws.omegaTwo_spec.2.1 _ sp.short
  have proj := cut_projection it (ord_mem o v) ct
  exact ⟨((Nₛ).valid _).mpr (proj.restrict _ (o.1 _ v _ kt) _ _ (((Nₛ).valid _).mp hp) pr).1,
    nx.data.closed _ _ _ pa (nx.data.coords _ kt) pr⟩

include nx sp in
theorem all_prefixes (z : Generic Ω Z)
    (hp : V.mem p (Nₛ).carrier) (pa : V.mem p A₁)
    (lim : NoLast V t) :
    p ∈ Rows M z (Nₛ).carrier A₁ t γ ↔
      ∀ i, V.mem i W → ∀ q, Bank13B2.Prefix V p (V.app j i) q →
        q ∈ Rows M z (Nₛ).carrier A₁ t γ := by
  have cv (k) (kt : V.mem k t) (_ : support V p k) : ∃ l, V.mem l t ∧ V.mem k l :=
    ⟨_,lim _ kt,(V.mem_succ _ _).mpr (.inr rfl)⟩
  rw [sections M z (Nₛ).carrier A₁ t γ p hp pa (fun k => V.mem k t) cv
    (fun _ h _ r => restricted_back it ct nx sp hp pa h r)]
  constructor
  · exact fun h i iw => h _ (sp.onto.1.2 _ iw).1
  intro h k kt
  obtain ⟨i,iw,rfl⟩ := sp.onto.2 _ kt
  exact h _ iw

end IU13B1.Gap
