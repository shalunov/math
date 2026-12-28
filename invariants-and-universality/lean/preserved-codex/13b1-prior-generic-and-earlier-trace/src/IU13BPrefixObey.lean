import IU13BPrefixGuarantee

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

variable {φ₀ ψ₀ : Formula}


include w₀ jk mt in
theorem obey [Countable V.obj] (sys : System V P' L' T' D' φ ψ)
    (ch : ChosenAt V φ P' L' T' D' M.carrier W f j d K p t q)
    (qG : q ∈ G) (o : V.Ordinal d) (hi : V.mem i W)
    (tr₀ : Named (Cross.graph (cut_order s'.it.orderOn ct)) M.carrier W f j d K β)
    (m : V.Product d A K) (shape : Hulls.Packet V A d p) (l : V.atPair p i u) :
    let N := Cross.graph (cut_order s'.it.orderOn ct)
    let z := segment_generic s'.it hk ct g
    let E := extension N z
    let e := checkInclusion N z
    let e₁ := checkInclusion s'.site (s'.before g)
    ∃ w, V.atPair q (V.app j i) w ∧ (s'.before g).name w ∈ s'.active g A' ∧
      ∃ I, Desk s'.site (s'.before g) M.carrier W f j d K i I ∧
        let y := interpret (s'.world g) I (e₁.j (V.app f u))
        (E.atPair (z.name β) (e.j i) (e.j u) ↔ OccursAt s' g y) ∧
          (Triple A' y → (s'.before g).name w = y ∧ E.atPair (z.name β) (e.j i) (e.j u)) := by
  intro N z E e e₁
  obtain ⟨w,l',tk⟩ := recover_ticket w₀ sys o m shape ch hi l
  have a' := active_entry sys g s' mt A' (v := w) ⟨q,qG,l'⟩
  obtain ⟨I,r,h⟩ := prefix_active w₀ s' g A' mt ct hk jk o hi tr₀ m
  obtain ⟨test,eq⟩ := h u (shape.location _ _ l).2.2
  refine ⟨w,l',a',I,r,test,?_⟩
  intro b
  have r' := Ticket.guarantee s' g A' sys tk r b
  exact ⟨r',(eq b).mpr (r' ▸ a')⟩

end IU13B1.Causal
