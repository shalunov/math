import IU13BGapLocalView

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

variable (sys : System V P L T D φ ψ) (ct : Cut V P t J)
    (nx : Next (Cross.graph (cut_order sys.iter.orderOn ct)) A U W D₁ t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)

    (sp : Spine V A a d W t j)
local notation "Nₛ" => Cross.graph (cut_order sys.iter.orderOn ct)
variable (bk : ReadBack M (Cross.graph (cut_order sys.iter.orderOn ct)).carrier W t j A₁ U₁ f₁ ι α γ δ)
    (z : Generic Ω Z)

def FirstLevels (V : ZFCModel.{0}) (J L A₁ : V.obj) (F : Set V.obj) :=
  ∀ k, V.sub k (V.succ V.empty) → ∀ Q, Cut V J k Q →
    Reading.LocalFilter V Q L A₁ (segment V F Q)

include nx sp in
theorem root_filters (g : Generic (internalOrder (cut_order sys.iter.orderOn ct)) G)
    (mc : Reading.Master V (Nₛ).carrier (Nₛ).edges A₁ q)
    (wt : ∀ i, V.mem i t → Window (cut_order sys.iter.orderOn ct) A₁ q i)
    (qg : q ∈ G) (lim : NoLast V t)
    (agree : FirstCut Nₛ M z G A₁ t γ V.empty) :
    FirstLevels V J L A₁ (Rows M z (Nₛ).carrier A₁ t γ) := by
  intro k u Q ck
  have kt : V.mem k t := by
    by_cases h : V.mem V.empty k
    · have eq : k = V.succ V.empty := by
        apply V.laws.ext
        intro x
        exact ⟨u _,fun m => ((V.mem_succ _ _).mp m).elim
          (fun i => (V.laws.empty_spec _ i).elim) (fun i => i.symm ▸ h)⟩
      exact eq.symm ▸ lim _ sp.positive
    have eq : k = V.empty := by
      apply V.laws.ext
      intro x
      refine ⟨fun w => ?_,fun m => (V.laws.empty_spec _ m).elim⟩
      obtain rfl := ((V.mem_succ _ _).mp (u _ w)).resolve_left (V.laws.empty_spec _)
      exact (h w).elim
    exact eq.symm ▸ sp.positive
  exact local_view sys ct nx sp z g mc wt qg kt (fun p e => agree p (early_mono u e)) ck

end IU13B1.Gap
