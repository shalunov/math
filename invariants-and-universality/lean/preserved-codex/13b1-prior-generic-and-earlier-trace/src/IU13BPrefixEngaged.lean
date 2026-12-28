import IU13BPrefixFirstTrace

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

def Engaged (M : Presentation Ω) (sys : System V P' L' T' D' φ ψ) (cut : Cut V P' k J)
    (hk : V.mem k V.omegaTwo) (h C' f₀ Q' R' a d A U f b π v W j p t l : V.obj) :=
  let N := Cross.graph (cut_order sys.iter.orderOn cut)
  ∃ q m q' K β μ R S D T σ ν x y f' u' y₀,
    Translation M N d A U f b π v W j K β μ R S D T σ ∧
    ChosenAt V φ P' L' T' D' M.carrier W f j d K p t q ∧
    (∀ i w, i ≠ V.empty → V.atPair q i w → V.atPair m i w) ∧
    Refines (internalOrder (cut_order sys.iter.orderOn cut)) q' m ∧
    Refines Ω y₀ p ∧
    BaseGraph N Q' R' f' ∧ Evaluator N h V.empty (V.succ V.one) V.empty u' ∧
    real V x ∧ real V y ∧
    ∀ {Z}, ∀ z : Generic Ω Z, y₀ ∈ Z →
      (extension M z).atPair (z.name f₀) (check M z x) (check M z y) ∧
      ∃ G, ∃ g : Generic (internalOrder sys.iter.orderOn) G,
        let z' := segment_generic sys.iter hk cut g
        let E := extension N z'
        m ∈ segment V G J ∧ q' ∈ segment V G J ∧
        RecordedAt N A S T σ q' l (Rows N z' M.carrier A W β) z' ∧
        FirstCut M N z' Z A W β a ∧
        Afterwards sys cut hk g M.carrier W f j a d K β p m ∧
        (∀ x y, real V x → real V y →
          ((extension M z).atPair (z.name f₀) (check M z x) (check M z y) ↔
            E.atPair (z'.name f') (check N z' x) (check N z' y))) ∧
        Admits N z' h ν ∧ (Admits N z' h σ → z'.name ν = z'.name σ) ∧
        ¬ (E.atPair (z'.name u') (z'.name ν) (check N z' x) ↔ V.atPair C' x y)

variable (sys : System V P' L' T' D' φ ψ)
    (s₀ : Cross.Stage V P' L' T' D' Q' R' V.empty)
    (m₀ : Mounted s₀ X₁ Y₁ U₁ H₁)

include w₀ m₀ in
theorem engage [Countable V.obj]
    (old : Opens Ω A₀ (fun Z F => Pull V U₀ ρ₀ F = Motion.View V U₀ Z) p)
    (live : Insists Ω A₀ (fun Z F => Pull V U₀ ρ₀ F = Motion.View V U₀ Z) p)
    (graph : Overlap.Recorded M A₀ U₀ ρ₀ f₀)
    (pair : Pairing V h) (bl : Blocks sys C' h)
    (o : V.Ordinal d) (mp : V.mem p M.carrier)
    (shape : ∀ x, V.mem x M.carrier → V.mem x A → Hulls.Packet V A d x)
    (pre : ∀ x, V.mem x I ↔ V.mem x M.carrier ∧ early V x a)
    (fix : ∀ {Z}, Generic Ω Z → ∀ x, V.mem x I ↔ x ∈ Z ∧ early V x a)
    (lI : V.mem I A) (lock : Locked V M.carrier I A f a)
    (good : ∀ x u, V.mem x M.carrier → V.atPair x a u → Triple A₀ (interpret V I u))
    (front : ∀ {Z F}, Generic Ω Z → Generic (tripleOrder A₀) F →
      Pull V U₀ ρ₀ F = Motion.View V U₀ Z →
      ∀ x, V.mem x M.carrier → early V x (V.succ a) →
        (x ∈ Z ↔ ∀ u, V.atPair x a u → interpret V I u ∈ F))
    (hk : V.mem k V.omegaOne) (tk : V.sub t k) (cut : Cut V P' k J)
    (ml : V.Map l V.omega B) :
    Engaged M sys cut (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ hk)
      h C' f₀ Q' R' a d A U f b π v W j p t l := by
  let N := Cross.graph (cut_order sys.iter.orderOn cut)
  have k' := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ hk
  obtain ⟨K,β,μ,R,S,D,T,σ,tr₀⟩ := translate w₀ N o
  obtain ⟨q,ch⟩ := choose sys M.carrier W f j d K p t
  obtain ⟨m,_,_,keep,u⟩ := install w₀ sys s₀ m₀ old live ch
  obtain ⟨mm,join⟩ := u k J tk k' cut
  obtain ⟨ν,norm⟩ := normalize N pair σ
  obtain ⟨f',eq⟩ := base_graph N Q' R'
  obtain ⟨u',ev⟩ := evaluator N h V.empty (V.succ V.one) V.empty
  obtain ⟨x,y,hx,hy,q',le,no⟩ := bl _ _ s₀.left s₀.right _ _ hk (tk _ w₀.spine.positive)
    cut _ _ m ν eq ev ⟨mm,fun g _ => (norm g).1⟩
  obtain ⟨_,u₀,hg⟩ := serving w₀ sys hk cut tr₀ le.1 ml
  obtain ⟨y₀,zp,supply⟩ := join _ (u₀.trans le)
  refine ⟨q,m,q',K,β,μ,R,S,D,T,σ,ν,x,y,f',u',y₀,tr₀,ch,keep,le,zp,eq,ev,hx,hy,?_⟩
  intro Z z hz
  obtain ⟨F,yg,rel,G',g',ux,st⟩ := supply z hz
  obtain ⟨G,g,rfl⟩ := enlarge_filter sys.iter k' cut g'
  have same (a b) (ha : real V a) (hb : real V b) :=
    (graph z yg rel a b ha hb).trans ((origin_graph s₀ m₀ yg st a b).trans (eq g' a b ha hb).symm)
  have init := first_trace w₀ s₀ m₀ cut k' (tk _ w₀.spine.positive) g' yg st z lock
    good (front z yg rel) shape (basal w₀ tr₀ g' pre fix lI)
  have qg := g'.weaker _ ux _ u₀
  have mg := g'.weaker _ qg _ le
  obtain ⟨yes,bad⟩ := no g' qg
  exact ⟨(same x y hx hy).mpr yes,G,g,mg,qg,hg g' ux,
    init,afterwards w₀ sys cut k' tk g ch keep mg.1 o (shape _ mp w₀.cond) tr₀,same,(norm g').1,(norm g').2,bad⟩


end IU13B1.Causal
