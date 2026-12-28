import IU13BPrefixOverlay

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


def Afterwards (sys : System V P' L' T' D' φ ψ) (cut : Cut V P' k J)
    (hk : V.mem k V.omegaTwo) (g : Generic (internalOrder sys.iter.orderOn) G)
    (E W f j a d K β p q : V.obj) :=
  let N := Cross.graph (cut_order sys.iter.orderOn cut)
  let z := segment_generic sys.iter hk cut g
  let B := extension N z
  let e := checkInclusion N z
  ∀ i, V.mem i W → i ≠ a →
    ∃ Q R, ∃ s' : Cross.Stage V P' L' T' D' Q R (V.app j i),
      ∃ X Y U H, Mounted s' X Y U H ∧
        ∃ A' : Stock (s'.world g), ∀ u, V.atPair p i u →
          ∃ w, V.atPair q (V.app j i) w ∧ (s'.before g).name w ∈ s'.active g A' ∧
            ∃ I, Desk s'.site (s'.before g) E W f j d K i I ∧
              let y := interpret (s'.world g) I ((checkInclusion s'.site (s'.before g)).j (V.app f u))
              (B.atPair (z.name β) (e.j i) (e.j u) ↔ OccursAt s' g y) ∧
                (Triple A' y → (s'.before g).name w = y ∧ B.atPair (z.name β) (e.j i) (e.j u))

include w₀ in
theorem afterwards [Countable V.obj] (sys : System V P' L' T' D' φ ψ)
    (cut : Cut V P' k J) (hk : V.mem k V.omegaTwo) (tk : V.sub t k)
    (g : Generic (internalOrder sys.iter.orderOn) G)
    (ch : ChosenAt V φ P' L' T' D' M.carrier W f j d K p t q)
    (keep : ∀ i w, i ≠ V.empty → V.atPair q i w → V.atPair q' i w)
    (qG : q' ∈ G) (o : V.Ordinal d) (shape : Hulls.Packet V A d p)
    (tr₀ : Translation M (Cross.graph (cut_order sys.iter.orderOn cut)) d A U f b π v W j K β μ R S D T σ) :
    Afterwards sys cut hk g M.carrier W f j a d K β p q' := by
  intro i hi ne
  have m := tk _ (w₀.spine.onto.1.2 _ hi).1
  have pos : V.app j i ≠ V.empty := fun eq => ne (w₀.spine.inj _ _ hi
    ((w₀.spine.coords _).mpr ⟨w₀.low,w₀.position,not_self⟩) (eq.trans w₀.spine.first.symm))
  obtain ⟨Q',l'⟩ := cut_exists V P' (V.app j i)
  obtain ⟨R',r'⟩ := cut_exists V P' (V.succ (V.app j i))
  obtain ⟨s',_,_,_,_,mt⟩ := mount sys (V.laws.omegaTwo_spec.1.1.1 _ hk _ m) l' r'
  obtain ⟨A'⟩ := stock_exists (s'.world g)
  refine ⟨_,_,s',_,_,_,_,mt,A',?_⟩
  intro u l
  obtain ⟨w,lw,tk⟩ := recover_ticket w₀ sys o tr₀.space shape ch hi l
  have l₀' := keep _ _ pos lw
  have a' := active_entry sys g s' mt A' (v := w) ⟨q',qG,l₀'⟩
  obtain ⟨I,r,h⟩ := prefix_active w₀ s' g A' mt cut hk m o hi tr₀.votes tr₀.space
  obtain ⟨test,eq⟩ := h u (shape.location _ _ l).2.2
  refine ⟨w,l₀',a',I,r,test,?_⟩
  intro b
  have e := Ticket.guarantee s' g A' sys tk r b
  exact ⟨e,(eq b).mpr (e ▸ a')⟩

end IU13B1.Causal
