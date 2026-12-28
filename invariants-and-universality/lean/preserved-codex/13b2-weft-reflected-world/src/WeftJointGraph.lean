import WeftPairedPossibility
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}

def JointTests (M : Presentation O) (A B : V.obj) (r : GraphReader V) (X Y K π i : V.obj) :=
  Count V B ∧ ∀ x y, V.mem x (C V) → ¬V.mem x B → V.mem y (C V) →
    (V.atPair A x y ↔ jointPossible M r X Y K π i x y True) ∧
    (¬V.atPair A x y ↔ jointPossible M r X Y K π i x y False)

/-- Both signs use a single paired circuit, not a table of sections indexed
by old reals. Each test only queries one input pair. -/
theorem joint_graph [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (k : Cut V P V.omegaOne Q) (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G)
    (c : Circuit V X Y U F) (m : V.mem i X) (d : Grid V π) (K A : V.obj) :
    let E := extension M g
    let e := checkInclusion M g
    ∃ Q₀ R₀, ∃ s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty, (∃ N Y U S, Mounted s N Y U S) ∧
    ∃ series v H, OnOld V Q₀ R₀ G e series v H ∧
      (∀ x, V.mem x (C V) → ∃ y, V.mem y (C V) ∧ e.j y = E.app v (e.j x)) ∧
    ∀ z, jointPoint V A X Y K π i e v z →
    ∃ a R, V.mem a V.omegaOne ∧ V.mem V.empty a ∧ Count V a ∧ ∃ l : Cut V P a R,
      ∃ h : Generic (internalOrder (cut_order sys.iter.orderOn l)) (segment V G R),
        let N := Cross.graph (cut_order sys.iter.orderOn l)
        ∃ j : Inclusion (extension N h) E,
          (∀ i, j.j ((checkInclusion N h).j i) = e.j i) ∧
          ∃ p τ, p ∈ segment V G R ∧ j.j (h.name τ) = z ∧
            ∃ t q B, readsGraph N t Q₀ R₀ p q τ ∧ JointTests N A B t X Y K π i := by
  obtain ⟨D,f,w,r,j⟩ := compile_joint c m K π
  obtain ⟨Q₀,R₀,s,w₀,series,v,H,k₀,h,t⟩ := graph_tests sys k M g w r A
  refine ⟨Q₀,R₀,s,w₀,series,v,H,k₀,h,?_⟩
  intro z b
  obtain ⟨a,R,u,n,p,l,h₁,j₀,q₀,p₀,τ,y₀,v₀,_,t₀,q,B,c₀,b₀,o⟩ :=
    t z ((joint_iff c m d j _ _ _ _).mp b)
  refine ⟨a,R,u,n,p,l,h₁,j₀,q₀,p₀,τ,y₀,v₀,t₀,q,B,c₀,b₀,?_⟩
  intro x y l₀ i₀ n₀
  obtain ⟨h₂,h₃⟩ := o x y l₀ i₀ n₀
  exact ⟨h₂.trans (paired_possible c m d (j x l₀) _ _ _ _),
    h₃.trans (paired_possible c m d (j x l₀) _ _ _ _)⟩

end IU13B2.Dyadic.InternalTree.Loom
