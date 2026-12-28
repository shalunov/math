import IU13BGapDecisionDense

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

    (sh : ∀ x, V.mem x (Cross.graph ordr).carrier → V.mem x A → Hulls.Packet V A d x)
    (next : ClosedNext V A) (lim : NoLast V d) (top : V.mem d V.omegaTwo)
    (proj : Projections V P L)

def Visits (M : Presentation Ω) (other : OrderOn V P' L') (A W β j t q A₁ : V.obj)
    (Z F : Set V.obj) :=
  ∀ i, V.mem i t → ∃ G, Generic (internalOrder other) G ∧ q ∈ G ∧
    ∀ x ∈ G, early V x i → ∀ k, V.mem k W →
      ∃ Y, ∃ g : Generic (internalOrder other) Y, q ∈ Y ∧ x ∈ Y ∧
        (∀ p, V.mem p A₁ → V.mem p P' → early V p (V.app j k) → (p ∈ F ↔ p ∈ Y)) ∧
        Fit M (Cross.graph other) g A W β k Z

variable (hit : Visits M other A W β j t q A₁ Z G₀) (sp : Spine V A a d W t j)

include hit sp in
theorem visits_approach : Approaches other A₁ t q G₀ := by
  intro i it
  obtain ⟨G,g,m,h⟩ := hit _ it
  refine ⟨G,g,m,?_⟩
  intro x xg e l lt
  obtain ⟨k,kw,rfl⟩ := sp.onto.2 _ lt
  obtain ⟨Y,y,u,v,s,_⟩ := h _ xg e _ kw
  exact ⟨Y,y,u,v,s⟩

include hit sp in
theorem simultaneous (pr : Projections V P' L')
    (instant : Timely V P' L' A₁ q t)
    (cls : Reading.ClosedPrefixes V A₁) (all : V.sub t A₁)
    (up : ∀ p, V.mem p A₁ → V.mem p P' →
      (∀ i, V.mem i t → ∀ x, Bank13B2.Prefix V p i x → x ∈ G₀) → p ∈ G₀)
    (b' : V.mem B A₁) (h : DenseOn V P' L' B) :
    ∃ d ∈ G₀, V.mem d B ∧ ∀ k, V.mem k W →
      ∃ Y, ∃ g : Generic (internalOrder other) Y, d ∈ Y ∧ Fit M (Cross.graph other) g A W β k Z := by
  obtain ⟨i,it,ok⟩ := instant _ b' h
  obtain ⟨Y,z,qz,w⟩ := hit _ it
  obtain ⟨r,m,x,c,xp,e,rx,db,da,guard'⟩ := find_early other ok z qz
  have xz := z.weaker _ m _ ⟨z.valid _ m,xp,rx⟩
  have dp := h.1 _ db
  have sub := V.laws.omegaTwo_spec.1.1.1 _ (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ sp.short)
  have lift : ∀ k, V.mem k W →
      (∀ y, Bank13B2.Prefix V c (V.app j k) y → y ∈ G₀) ∧
      ∃ H, ∃ g : Generic (internalOrder other) H, c ∈ H ∧ Fit M (Cross.graph other) g A W β k Z := by
    intro k kw
    obtain ⟨H,g,qh,xh,test,fit⟩ := w _ xz e _ kw
    obtain ⟨s,j',v',u'⟩ := g.directed _ qh _ xh
    have dh := g.weaker _ j' c ⟨g.valid _ j',dp,guard' _ (g.valid _ j') v'.2.2 u'.2.2⟩
    refine ⟨?_,H,g,dh,fit⟩
    intro y above
    have kt := (sp.onto.1.2 _ kw).1
    have f₀ := pr.restrict _ (sub _ kt) _ _ dp above
    exact (test _ (cls _ _ _ da (all _ kt) above) f₀.1 (prefix_early above)).mpr
      (g.weaker _ dh _ ⟨dp,f₀.1,f₀.2.1⟩)
  refine ⟨c,up _ da dp ?_,db,fun _ kw => (lift _ kw).2⟩
  intro k kt
  obtain ⟨l,lw,rfl⟩ := sp.onto.2 _ kt
  exact (lift _ lw).1

end IU13B1.Gap
