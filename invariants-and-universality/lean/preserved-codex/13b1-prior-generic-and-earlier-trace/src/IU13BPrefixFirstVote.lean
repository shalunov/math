import IU13BPrefixStart

namespace IU13B1.Causal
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
variable {δ : Rule}
variable {o : V.obj}
variable {β : V.obj}
variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable {Ω₁ : IU11121.Forcing.Order V.toSets} {M₁ : Presentation Ω₁}
variable {h : V.obj}
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {U₀ ρ₀ f₀ f' u' g' z' C' B' τ' t' U' : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable {φ₀ ψ₀ : Formula} {u₁ v₂ : V.obj}


variable (s' : Cross.Stage V P' L' T' D' Q' R' V.empty)
    (mt : Mounted s' X₁ Y₁ U₁ H₁)
    (ct : Cut V P' k J) (hk : V.mem k V.omegaTwo) (nk : V.mem V.empty k)

include mt hk nk in
theorem first_vote [Countable V.obj]
    (g : Generic (internalOrder (cut_order s'.it.orderOn ct)) G)
    (z : Generic (tripleOrder A₀) Z) (st : Starts V Q' R' G Z)
    (bas : Basal M (Cross.graph (cut_order s'.it.orderOn ct)) g I a A f W β)
    (u₀ : V.mem u A) (good : Triple A₀ (interpret V I u))
    (fixed' : interpret V (V.app f I) (V.app f u) = interpret V I u) :
    let N := Cross.graph (cut_order s'.it.orderOn ct)
    let e := checkInclusion N g
    (extension N g).atPair (g.name β) (e.j a) (e.j u) ↔ interpret V I u ∈ Z := by
  intro N e
  obtain ⟨G',g',rfl⟩ := enlarge_filter s'.it hk ct g
  have sub : V.sub (V.succ V.empty) k := fun x h => ((V.mem_succ _ _).mp h).elim
    (fun j => (V.laws.empty_spec _ j).elim) (fun b => b.symm ▸ nk)
  have init : Starts V Q' R' G' Z := fun p hp =>
    (and_iff_left (cut_inside s'.right ct sub _ hp)).symm.trans (st _ hp)
  obtain ⟨A'⟩ := stock_exists (s'.world g')
  obtain ⟨ι,i,c⟩ := at_stage s' g' A' mt ct hk nk
  refine (bas.2.2 _ u₀).trans ((c _ _ _ (triple_up _ A' good) ?_).trans
    (start_active s' g' A' mt z init good))
  exact (i _).trans ((congrArg e.j fixed'.symm).trans (interpret_lift e _ _))

end IU13B1.Causal
