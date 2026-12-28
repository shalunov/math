import IU13BGapPredense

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


variable (s₀ : Cross.Stage V P L T D Q R a)
    (g : Generic (internalOrder s₀.it.orderOn) G) (k₀ : Cut V P d J)
    (dd : V.mem d V.omegaTwo) (ai : V.mem a d)

include s₀ g k₀ dd ai in
theorem below_prior (v : Viable V J a (segment V G Q) p) (u : V.mem i a)
    (h : Bank13B2.Prefix V p i q) :
    Viable V J a (segment V G Q) q ∧ V.atPair L p q ∧
    (∀ z, Viable V J a (segment V G Q) z → early V z i → V.atPair L p z → V.atPair L q z) ∧
    (∀ z, Viable V J a (segment V G Q) z → early V z i →
      ∃ y, Viable V J a (segment V G Q) y ∧ V.atPair L y p ∧ V.atPair L y z) := by
  have o := ord_mem V.laws.omegaTwo_spec.1.1 dd
  have sub := (ord_mem o ai).1 _ u
  have id := o.1 _ ai _ u
  have ib := V.laws.omegaTwo_spec.1.1.1 _ dd _ id
  obtain ⟨hp,x,gx,px⟩ := v
  obtain ⟨m,b,k,_⟩ := at_cut s₀.it o k₀ (o.1 _ id) ib _ _ hp h
  have e := early_mono sub (prefix_early h)
  have pv := ((k₀ _).mp m).1
  have qx := (s₀.it.projections.restrict _ ib _ _ ((s₀.left _).mp gx.2).1
    ((Bank13B2.shorten px sub).mpr h)).2.1
  have mq := (s₀.left _).mpr ⟨pv,e⟩
  have qg := (s₀.before g).weaker _ gx _ ⟨gx.2,mq,qx⟩
  refine ⟨⟨m,q,qg,earlier_prefix s₀.it pv e⟩,b,fun _ w => k _ w.1,?_⟩
  intro z vz ez
  obtain ⟨zm,t,tg,r⟩ := vz
  obtain rfl := eq_pre r (earlier_prefix s₀.it ((k₀ _).mp zm).1 (early_mono sub ez))
  obtain ⟨s,sg,sx,sz⟩ := (s₀.before g).directed _ gx _ tg
  have w := at_cut s₀.it o k₀ (o.1 _ ai) s₀.here
  obtain ⟨y,ym,yp,ys⟩ := (w _ _ hp px).2.2.2 s (cut_inside s₀.left k₀ (o.1 _ ai) _ sg.2)
    ((s₀.left _).mp sg.2).2 sx.2.2
  exact ⟨y,⟨ym,_,sg,ys⟩,yp,(cut_order s₀.it.orderOn k₀).transitive _ _ _ ym
    (cut_inside s₀.left k₀ (o.1 _ ai) _ sg.2) zm (w _ _ ym ys).2.1 sz.2.2⟩

end IU13B1.Gap
