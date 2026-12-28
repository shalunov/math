import IU13BPriorRelativize

namespace IU13B1.Prior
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


open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h : V.obj} {env : Env V}
variable {α : Property}

theorem reduced (M : Presentation Ω) (c : Fragment.Collapse V H A U f l₀)
    (old : V.mem M.carrier A) (edge : V.mem M.edges A) :
    Ordered V (V.app f M.carrier) (V.app f M.edges) := by
  have o := Certificate.ordered M
  refine ⟨?_,?_,?_⟩
  · intro p m
    obtain ⟨r,ar,j,rfl⟩ := (c.graph.image old).mp m
    exact (c.graph_entry edge ar ar).mpr (o.1 _ j)
  · intro p q m
    obtain ⟨r,s,ar,as',rfl,rfl,l⟩ := reflects_edge M c edge m
    exact ⟨(c.reflects ar old).mpr ((M.valid _).mpr l.1),
      (c.reflects as' old).mpr ((M.valid _).mpr l.2.1)⟩
  intro p q r h j
  obtain ⟨u,v,au,av,rfl,rfl,l⟩ := reflects_edge M c edge h
  obtain ⟨w,t,aw,at',e,rfl,k⟩ := reflects_edge M c edge j
  obtain rfl := c.injective _ _ aw av e
  exact (c.graph_entry edge au at').mpr ((M.edge _ _).mpr (l.trans k))

theorem restricted (M : Presentation Ω) (c : Fragment.Collapse V H A U f l₀)
    (old : V.mem M.carrier A) (edge : V.mem M.edges A)
    (pow : V.mem (V.power M.carrier) A) (y : Induced V U (V.app f M.carrier) (V.app f M.edges) G) :
    Sparse.Local V (V.app f M.carrier) (V.app f M.edges) (V.app f (V.power M.carrier)) G :=
  y.localize (reduced M c old edge) (c.transitive _ (c.maps.1.2 _ pow).1)

end IU13B1.Prior
