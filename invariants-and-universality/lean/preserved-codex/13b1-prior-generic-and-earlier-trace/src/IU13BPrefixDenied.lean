import IU13BPrefixPositions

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


def Denied (M : Presentation Ω) (sys : System V P' L' T' D' φ ψ) (cut : Cut V P' k J)
    (hk : V.mem k V.omegaTwo) (g : Generic (internalOrder sys.iter.orderOn) G)
    (h C' Q' R' d A U f b π v W j p t l : V.obj) :=
  let N := Cross.graph (cut_order sys.iter.orderOn cut)
  let z := segment_generic sys.iter hk cut g
  let E := extension N z
  ∃ q q' K β μ R S D T σ ν x y f' u',
    Translation M N d A U f b π v W j K β μ R S D T σ ∧
    ChosenAt V φ P' L' T' D' M.carrier W f j d K p t q ∧
    q ∈ segment V G J ∧ q' ∈ segment V G J ∧
    RecordedAt N A S T σ q' l (Rows N z M.carrier A W β) z ∧
    Receives sys cut hk g M.carrier W f j d K β p q ∧
    BaseGraph N Q' R' f' ∧ Evaluator N h V.empty (V.succ V.one) V.empty u' ∧
    real V x ∧ real V y ∧ E.atPair (z.name f') (check N z x) (check N z y) ∧
    Admits N z h ν ∧ (Admits N z h σ → z.name ν = z.name σ) ∧
    ¬ (E.atPair (z.name u') (z.name ν) (check N z x) ↔ V.atPair C' x y)

include w₀ in
theorem denied [Countable V.obj] (sys : System V P' L' T' D' φ ψ)
    (pair : Pairing V h) (bl : Blocks sys C' h)
    (left' : Cut V P' V.empty Q') (r₀ : Cut V P' (V.succ V.empty) R')
    (o : V.Ordinal d) (shape : Hulls.Packet V A d p)
    (hk : V.mem k V.omegaOne) (tk : V.sub t k) (cut : Cut V P' k J)
    (ml : V.Map l V.omega B) :
    ∃ G, ∃ g : Generic (internalOrder sys.iter.orderOn) G,
      Denied M sys cut (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ hk)
        g h C' Q' R' d A U f b π v W j p t l := by
  let N := Cross.graph (cut_order sys.iter.orderOn cut)
  let O' := internalOrder (cut_order sys.iter.orderOn cut)
  have k' := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ hk
  obtain ⟨K,β,μ,R,S,D,T,σ,tr₀⟩ := translate w₀ N o
  obtain ⟨q,ch⟩ := choose sys M.carrier W f j d K p t
  have y := ch.legal sys w₀.spine.short
  have mq := (cut _).mpr ⟨y.1,early_mono tk y.2⟩
  obtain ⟨ν,norm⟩ := normalize N pair σ
  obtain ⟨f',eq⟩ := base_graph N Q' R'
  obtain ⟨u',ev⟩ := evaluator N h V.empty (V.succ V.one) V.empty
  obtain ⟨x,y,hx,hy,q',le,no⟩ := bl _ _ left' r₀ _ _ hk (tk _ w₀.spine.positive)
    cut _ _ q ν eq ev ⟨mq,fun g _ => (norm g).1⟩
  obtain ⟨s',u₀,hg⟩ := serving w₀ sys hk cut tr₀ le.1 ml
  obtain ⟨Z,z,hz⟩ := IU11121.Forcing.generate O' u₀.1
  obtain ⟨G,g,rfl⟩ := enlarge_filter sys.iter k' cut z
  have qg := z.weaker _ hz _ u₀
  have a' := z.weaker _ qg _ le
  obtain ⟨yes,bad⟩ := no z qg
  exact ⟨G,g,q,q',K,β,μ,R,S,D,T,σ,ν,x,y,f',u',tr₀,ch,a',qg,hg z hz,
    positions w₀ sys cut k' tk g ch a'.1 o shape tr₀,eq,ev,hx,hy,yes,(norm z).1,(norm z).2,bad⟩

end IU13B1.Causal
