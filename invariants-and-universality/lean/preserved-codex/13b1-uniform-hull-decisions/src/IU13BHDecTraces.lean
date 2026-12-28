import IU13BHDecTrail

namespace IU13B1.HullDecisions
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

open IU13B1.Gap

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}


def Agrees (V : ZFCModel.{0}) (P A i : V.obj) (G Z : Set V.obj) :=
  ∀ x, V.mem x A → V.mem x P → early V x i → (x ∈ G ↔ x ∈ Z)

def UniformAt (ordr : OrderOn V P L) (A t q : V.obj) :=
  ∀ D, V.mem D A → DenseOn V P L D →
    ∃ i, V.mem i t ∧ ∀ G, Generic (internalOrder ordr) G → q ∈ G →
      ∃ d, V.mem d D ∧ V.mem d A ∧ ∀ Z, Generic (internalOrder ordr) Z →
        q ∈ Z → Agrees V P A i G Z → d ∈ Z

variable (it : Iteration V P L T D₀) (ct : Cut V P t J)
    (ht : V.mem t V.omegaTwo) (lim : NoLast V t)
    (ti : V.mem i t) (ci : Cut V P i Q)
    (fr : Front V P Q L A i b F) (tr : Tracks V J L t q F)
    (g : Generic (internalOrder (cut_order it.orderOn ct)) G)
    (gen : Generic (internalOrder (cut_order it.orderOn ct)) Z)

include ct it ht ti ci fr g tr in
theorem selected (pre : Bank13B2.Prefix V q i b) (m : q ∈ G) :
    ∃ x d, V.atPair F x d ∧ x ∈ G := by
  obtain ⟨B,h⟩ := V.cut J (push F (V.env L)) (fun s => ∃ x r, V.atPair (s 1) x r ∧ V.atPair (s 2) (s 0) x)
    (by int16410)
  obtain ⟨x,n,u⟩ := g.ground B
  rcases u with pos|neg
  · obtain ⟨_,v,r,d,l⟩ := (h _).mp pos
    have vj := cut_inside ci ct ((ord_mem V.laws.omegaTwo_spec.1.1 ht).1 _ ti) _ (fr.1 _ _ d).1
    exact ⟨_,_,d,g.weaker _ n _ ⟨g.valid _ n,vj,l⟩⟩
  obtain ⟨y,k,a,e⟩ := g.directed _ m _ n
  have oj := ord_mem V.laws.omegaTwo_spec.1.1 ht
  obtain ⟨v,d,w,vf,wj,wy,wv,_⟩ := Rise.advance it (V.laws.omegaTwo_spec.1.1.1 _ ht _ ti)
    ci ct oj (oj.1 _ ti) fr (g.valid _ m) pre tr (g.valid _ k) a.2.2
  have wx := (cut_order it.orderOn ct).transitive _ _ _ wj (g.valid _ k) (g.valid _ n) wy e.2.2
  exact (neg w ⟨wj,g.valid _ n,wx⟩ ((h _).mpr ⟨wj,v,d,vf,wv⟩)).elim

include ct it ht ti g gen in
theorem excludes_other (xg : x ∈ G) (yz : y ∈ Z) (a : Agrees V J A i G Z)
    (k : SplitBy V P L A i x y) : False := by
  obtain ⟨u,p,v,e,r,h⟩ := k
  have uj := (ct _).mpr ⟨p,early_mono ((ord_mem V.laws.omegaTwo_spec.1.1 ht).1 _ ti) e⟩
  have uz := (a _ v uj e).mp (g.weaker _ xg _ ⟨g.valid _ xg,uj,r⟩)
  obtain ⟨w,m,l,f⟩ := gen.directed _ yz _ uz
  exact h ⟨_,((ct _).mp (gen.valid _ m)).1,l.2.2,f.2.2⟩

end IU13B1.HullDecisions
