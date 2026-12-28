import IU13BPriorRelation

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


variable (o' : OrderOn V J L) (c' : Cut V J a Q)
    (N' : Presentation (internalOrder (cut_order o' c')))
    (h' : Generic (internalOrder (cut_order o' c')) Z)
    (g' : Generic (internalOrder o') G) (seg : Z = segment V G Q)
    (ck : CheckMap N' J X U) (rep : Report V J Q L U N'.edges X R)

include g' seg ck rep in
theorem reported (i : V.mem τ X) (j : V.mem r J) :
    Bank13B2.read V G R (V.ordered τ r) ↔ r ∈ G ∧
      (extension N' h').mem ((checkInclusion N' h').j r) (h'.name τ) := by
  change _ ↔ r ∈ G ∧ h'.mem (check N' h' r) (h'.name τ)
  constructor
  · rintro ⟨p,k,l⟩
    have v := g'.valid _ k
    obtain ⟨q,n,q₀,pq,pr,t',b'⟩ := (rep _ _ _ i j v).mp l
    have qg : q ∈ Z := seg.symm ▸
      (show q ∈ segment V G Q from ⟨g'.weaker _ k _ ⟨v,((c' _).mp q₀).1,pq⟩,q₀⟩)
    rw [check_eq N' h' (ck.label _ _ t')]
    exact ⟨g'.weaker _ k _ ⟨v,j,pr⟩,
      (satisfaction N' h' (.mem 0 1) (push n (V.env τ))).mpr ⟨q,qg,b'⟩⟩
  rintro ⟨rg,b⟩
  let n := V.app U r
  have t' := (ck.graph.2 r j).2
  rw [check_eq N' h' (ck.label _ _ t')] at b
  obtain ⟨q,k,y⟩ := (satisfaction N' h' (.mem 0 1) (push n (V.env τ))).mp b
  rw [seg] at k
  obtain ⟨p,pg,pq,pr⟩ := g'.directed _ k.1 _ rg
  exact ⟨p,pg,(rep _ _ _ i j (g'.valid _ pg)).mpr ⟨q,n,k.2,pq.2.2,pr.2.2,t',y⟩⟩

end IU13B1.Prior
