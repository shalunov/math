import IU13BPrefixRawSlot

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
variable {V' : ZFCModel.{0}} (e : Inclusion V V')
variable {x₁ y₂ c₁ z₂ E₂ : V'.obj}
variable {M₂ : V.obj} {O₁ : V.obj}

variable (s' : Cross.Stage V P' L' T' D' Q' R' (V.app j i))
    (g : Generic (internalOrder s'.it.orderOn) G)
    (A' : Stock (s'.world g)) (mt : Mounted s' X₁ Y₁ U₁ H₁)
    (ct : Cut V P' k J) (hk : V.mem k V.omegaTwo) (jk : V.mem (V.app j i) k)


include w₀ jk in
theorem actual_vote (o : V.Ordinal d) (hi : V.mem i W)
    (r : Named (Cross.graph (cut_order s'.it.orderOn ct)) M.carrier W f j d K β)
    (m : V.Product d A K)
    {I : (s'.world g).obj} (r₀ : Desk s'.site (s'.before g) M.carrier W f j d K i I) :
    let N := Cross.graph (cut_order s'.it.orderOn ct)
    let z := segment_generic s'.it hk ct g
    let E := extension N z
    let e := checkInclusion N z
    let e₁ := checkInclusion s'.site (s'.before g)
    ∀ u, V.mem u A → (E.atPair (z.name β) (e.j i) (e.j u) ↔
      OccursAt s' g (interpret (s'.world g) I (e₁.j (V.app f u)))) := by
  intro N z E e e₁ u hu
  obtain ⟨ι,b',k',t'⟩ := before_slot s' g ct hk jk
  have past₁ := desk_transfer w₀ (B₀ := N) (M₁ := s'.site) z (s'.before g) ι b' k' o hi r r₀
  have l := ((w₀.spine.coords _).mp hi).2.1
  have mi := w₀.main.collapse.maps.1
  have j₀ := w₀.spine.onto.1
  refine ((r z).eqn ((e.mem _ _).mpr l) ((e.graph _ _ _).mpr
    ((product_entry m _ _).mpr ⟨l,hu⟩))).trans ?_
  refine (read_slot (StemCode.lift_map e j₀) (StemCode.lift_map e mi)
    ((e.mem _ _).mpr hi) ((e.mem _ _).mpr hu) past₁).trans ?_
  rw [StemCode.lift_app e j₀ hi,StemCode.lift_app e mi hu]
  exact t' _ _

include w₀ jk mt in
theorem prefix_active (o : V.Ordinal d) (hi : V.mem i W)
    (r : Named (Cross.graph (cut_order s'.it.orderOn ct)) M.carrier W f j d K β)
    (m : V.Product d A K) :
    let N := Cross.graph (cut_order s'.it.orderOn ct)
    let z := segment_generic s'.it hk ct g
    let E := extension N z
    let e := checkInclusion N z
    let e₁ := checkInclusion s'.site (s'.before g)
    ∃ I, Desk s'.site (s'.before g) M.carrier W f j d K i I ∧
      ∀ u, V.mem u A → let y := interpret (s'.world g) I (e₁.j (V.app f u))
        (E.atPair (z.name β) (e.j i) (e.j u) ↔ OccursAt s' g y) ∧
        (Triple A' y → (E.atPair (z.name β) (e.j i) (e.j u) ↔ y ∈ s'.active g A')) := by
  intro N z E e e₁
  obtain ⟨I,r₀⟩ := desk s'.site (s'.before g) o w₀.main.collapse.maps.1 M.carrier W j K i
  refine ⟨I,r₀,?_⟩
  intro u l y
  have q₀ := actual_vote w₀ s' g ct hk jk o hi r m r₀ _ l
  exact ⟨q₀,fun tr' => q₀.trans (occurs_active s' g A' mt tr')⟩

end IU13B1.Causal
