import IU13BPrefixLookup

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


theorem table_map (w : Collapse V H A U f l₀) (high : V.isTrans H) (i : missed ∈ l₀)
    (m : V.Map v T R) (g : V.mem v A) (t' : V.mem T A) (r' : V.mem R A) :
    V.Map (V.app f v) (V.app f T) (V.app f R) ∧
    ∀ x, V.mem x T → V.mem x A → V.app (V.app f v) (V.app f x) = V.app f (V.app v x) := by
  have row (x) (l : V.mem x A) (h : V.mem x T) :=
    (w.graph_entry g l (lookup w high i m g l h)).mpr (m.2 _ h).2
  have u : V.Rel (V.app f T) (V.app f R) (V.app f v) (V.atPair (V.app f v)) := by
    refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
    intro z a
    obtain ⟨q,k,b',rfl⟩ := (w.graph.image g).mp a
    obtain ⟨x,bx,rfl⟩ := m.1 _ b'
    obtain ⟨k₁,k₂⟩ := w.unpack k
    exact ⟨_,_,(w.reflects k₁ t').mpr bx,(w.reflects k₂ r').mpr (m.2 _ bx).1,w.ordered k⟩
  have e : V.Map (V.app f v) (V.app f T) (V.app f R) := by
    refine (u.map ?_).1
    intro x hx
    obtain ⟨a,l,k,rfl⟩ := (w.graph.image t').mp hx
    have y := lookup w high i m g l k
    refine ⟨_,(w.reflects y r').mpr (m.2 _ k).1,row _ l k,?_⟩
    intro z hz eq
    obtain ⟨c,p',_,rfl⟩ := (w.graph.image r').mp hz
    exact congrArg (V.app f) (map_at m ((w.graph_entry g l p').mp eq)).symm
  exact ⟨e,fun x a l => map_at e (row _ l a)⟩

end IU13B1.Causal
