import IU13BPriorLeast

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


theorem first_drop (sys : System V P L T D φ ψ) (gen : Generic (internalOrder sys.iter.orderOn) G)
    (o : V.Ordinal d) (hp : V.mem p P) (hd : early V p d) (ng : p ∉ G) :
    ∃ j v x y, V.mem j d ∧ V.atPair p j v ∧ Bank13B2.Prefix V p j x ∧ x ∈ G ∧
      Bank13B2.Prefix V p (V.succ j) y ∧ y ∉ G := by
  have bad : ∃ i u x, V.atPair p i u ∧ Bank13B2.Prefix V p (V.succ i) x ∧ x ∉ G := by
    by_contra none
    apply ng
    apply (support_test sys gen hp).mpr
    rintro i ⟨u,m⟩ x pr
    by_contra no
    exact none ⟨_,_,_,m,pr,no⟩
  obtain ⟨i,u,z,m,r,n⟩ := bad
  obtain ⟨j,v,y,jd,hv,ry,n',l⟩ := least_miss (Cross.graph sys.iter.orderOn) gen o
    (hd _ ⟨_,m⟩) m r n
  obtain ⟨x,rx⟩ := prefix_exists V p j
  refine ⟨_,_,_,_,jd,hv,rx,?_,ry,n'⟩
  have oj := ord_mem o jd
  have hx := prefix_condition sys.iter hp oj rx
  apply (support_test sys gen hx).mpr
  intro k a t pr
  have kj := prefix_early rx _ a
  obtain ⟨w,b⟩ := a
  obtain ⟨t',r'⟩ := prefix_exists V p (V.succ k)
  obtain rfl := eq_pre pr (shorten (Wadge.sub_succ oj kj) rx r')
  exact l k w _ kj ((rx _).mp b).1 r'

theorem not_before (it : Iteration V P L T D) (gen : Generic (internalOrder it.orderOn) G)
    (ha : V.mem a V.omegaTwo) (pa : Bank13B2.Prefix V p a q) (qg : q ∈ G)
    (r : Bank13B2.Prefix V p (V.succ i) x) (ng : x ∉ G) : ¬ V.mem i a := by
  intro m
  have g := shorten (Wadge.sub_succ (ord_mem V.laws.omegaTwo_spec.1.1 ha) m) pa r
  have k := it.projections.restrict _ (next_coord (V.laws.omegaTwo_spec.1.1.1 _ ha _ m)) _ _ (gen.valid _ qg) g
  exact ng (gen.weaker _ qg _ ⟨gen.valid _ qg,k.1,k.2.1⟩)

end IU13B1.Prior
