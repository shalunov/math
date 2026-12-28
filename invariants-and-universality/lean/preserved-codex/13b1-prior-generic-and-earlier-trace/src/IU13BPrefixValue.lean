import IU13BPrefixPriorImage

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


theorem prior_fixed (w : Collapse V H A U f l₀) (high : V.isTrans H) (i : missed ∈ l₀)
    (e : Read.Evaluation V T F R v) (l : Listing V T F v b)
    (g : V.mem v A) (t' : V.mem T A) (r' : V.mem R A) (q' : V.mem F A) (bs : V.mem b A)
    (tx : V.mem x T) (ax : V.mem x A) (W' : Stock V) (val : Triple W' (interpret V F x)) :
    interpret V (V.app f F) (V.app f x) = interpret V F x := by
  have m := prior_image w high i e l g t' r' q' bs
  have o : V.app v x = interpret V F x := (interprets V F x).choose_spec _ _ _ e tx
  have r : V.app (V.app f v) (V.app f x) = interpret V (V.app f F) (V.app f x) :=
    (interprets V _ _).choose_spec _ _ _ m ((w.reflects ax t').mpr tx)
  rw [←r,(table_map w high i e.map g t' r').2 _ tx ax,o]
  exact w.triple val (o ▸ lookup w high i e.map g ax tx)

open IU13B1.BranchLift
variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (stock : Stock (s₀.world g))
variable {Y₀ A₂ h₂ p₂ : (s₀.world g).obj}
  (k₀ : Cut V P d J) (dd : V.mem d V.omegaTwo) (ai : V.mem a d)
  (car : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (mt : Mounted s₀ X Y U H)
variable {P₂ L₂ T₂ D₂ f₂ : (s₀.world g).obj} {φ' ψ' : Formula}


include k₀ car mt in
theorem viable_value {v₂ : (s₀.world g).obj}
    (m : (s₀.world g).mem p₂ Y₀)
    (row : (s₀.world g).atPair p₂ ((checkInclusion s₀.site (s₀.before g)).j a) v₂) :
    Triple stock (interpret (s₀.world g) (filterObj s₀.site (s₀.before g)) v₂) := by
  let e := checkInclusion s₀.site (s₀.before g)
  obtain ⟨x,⟨xh,y,yz,pr⟩,rfl⟩ := (car _).mp m
  obtain ⟨u,v,xu,ua,rfl⟩ := Large.Emb.Eval.old_edge e row
  obtain rfl := e.inj _ _ ua
  obtain ⟨_,_,_,tab,_,_,_⟩ := mt.evaluated g stock
  obtain ⟨y',_,pr',rfl,z⟩ := ((s₀.it.conditions _).mp ((k₀ _).mp xh).1).2 _ _ xu
  have same : y = y' := V.laws.ext _ _ fun l => (pr l).trans (pr' l).symm
  rw [interpret_name]
  exact tab.names _ ⟨y',same ▸ yz,z⟩

end IU13B1.Causal
