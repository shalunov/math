import IU13BGapLocalize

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


variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (ordr : OrderOn V P L) (other : OrderOn V P' L')
variable (src : Source (Cross.graph ordr) a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (trn : Translation (Cross.graph ordr) (Cross.graph other) d A U f b π v W j K β μ R S D T σ)

variable (od : V.Ordinal d) (top : V.mem d V.omegaTwo) (next : ClosedNext V A)
   (lim : NoLast V d)
   (pro : Projections V P L)
   (ws : ∀ i, V.mem i d → ¬V.mem i a → Window ordr A c i)
   (wt : ∀ k, V.mem k t → Window other A₁ p' k)
   (wf : ∀ {Z}, ∀ z : Generic (internalOrder ordr) Z, c ∈ Z →
      ∃ η, Rows (Cross.graph ordr) z (Cross.graph ordr).carrier A W η = Reading.Trace V A Z)

def Panel (ordr : OrderOn V P L) (other : OrderOn V P' L')
    (A W f j d K β A₁ c p' i k : V.obj) :=
  ∀ Q Q', ∀ ct : Cut V P i Q, ∀ ct' : Cut V P' k Q',
    ∃ q q' ξ, Bank13B2.Prefix V c i q ∧ Bank13B2.Prefix V p' k q' ∧
      Reading.Master V Q L A q ∧ Reading.Master V Q' L' A₁ q' ∧
      Named (Cross.graph (cut_order other ct')) (Cross.graph ordr).carrier W f j d K ξ ∧
      ∀ {Z₁ G₁}, Generic (internalOrder (cut_order ordr ct)) Z₁ →
        ∀ g' : Generic (internalOrder (cut_order other ct')) G₁, q ∈ Z₁ → q' ∈ G₁ →
        Reading.Hits V Q L A Z₁ ∧ Reading.Hits V Q' L' A₁ G₁ ∧
        (∃ Z G, Generic (internalOrder ordr) Z ∧ Generic (internalOrder other) G ∧
          c ∈ Z ∧ p' ∈ G ∧ segment V Z Q = Z₁ ∧ segment V G Q' = G₁ ∧
          Reading.Hits V P L A Z ∧ Reading.Hits V P' L' A₁ G) ∧
        ∀ {Z G}, Generic (internalOrder ordr) Z → ∀ g : Generic (internalOrder other) G,
          c ∈ Z → segment V Z Q = Z₁ → segment V G Q' = G₁ →
          ∀ m, V.sub i m → (∀ x, V.mem x W → V.mem x m → V.mem x i) →
            (Fit (Cross.graph ordr) (Cross.graph other) g A W β m Z ↔
              Fit (Cross.graph ordr) (Cross.graph (cut_order other ct')) g' A W ξ i Z₁)

include src trn top next lim pro ws wt wf od in
theorem panel (id : V.mem i d) (na : ¬V.mem i a) (kt : V.mem k t) (bc : BeforeCut V W j i k) :
    Panel ordr other A W f j d K β A₁ c p' i k := by
  intro Q Q' ct ct'
  obtain ⟨q,hq⟩ := prefix_exists V c i
  obtain ⟨q',hq'⟩ := prefix_exists V p' k
  obtain ⟨ξ,h⟩ := name_chart (Cross.graph (cut_order other ct')) od trn.space
    (Cross.graph ordr).carrier W f j
  obtain ⟨mq,_,e⟩ := ws _ id na Q ct _ hq
  obtain ⟨mq',_,e'⟩ := wt _ kt Q' ct' _ hq'
  refine ⟨_,_,_,hq,hq',mq,mq',h,?_⟩
  intro Z₁ G₁ z g v v'
  obtain ⟨hit,Z,u,l,t,H⟩ := e z v
  obtain ⟨hit',G,u',l',t',H'⟩ := e' g v'
  refine ⟨hit,hit',⟨_,_,u,u',t,t',l,l',H,H'⟩,?_⟩
  intro Z' G' z₀ g₀ m j k n r b
  have ok := ord_mem (ord_mem V.laws.omegaOne_spec.1.1 src.spine.short) kt
  exact travel ordr other src trn od top next lim pro wf ct ct' (ord_mem od id) ok
    (od.1 _ id) bc h z₀ m g₀ g j k r b

end IU13B1.Gap
