import IU13BPriorDrop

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


def Vote (M : Presentation Ω) (g : Generic Ω G) (i u : V.obj) (b : Prop) :=
  let E := extension M g
  let e := checkInclusion M g
  ∀ F, Initial E (filterObj M g) (e.j i) F →
    (∀ B : Stock E, Triple B (interpret E F (e.j u))) ∧
    (Causal.Slot E (filterObj M g) E.omega (e.j i) F (e.j u) ↔ b)

theorem vote (sys : System V P L T D φ ψ) (gen : Generic (internalOrder sys.iter.orderOn) G)
    (ct : Cut V P d J) (hd : V.mem d V.omegaTwo) (hi : V.mem i d)
    (hp : V.mem p P) (entry : V.atPair p i u) (r₀ : Bank13B2.Prefix V p i x)
    (r₁ : Bank13B2.Prefix V p (V.succ i) y) (ok : x ∈ G) :
    Vote (Cross.graph (cut_order sys.iter.orderOn ct)) (segment_generic sys.iter hd ct gen)
      i u (y ∈ G) := by
  have b := V.laws.omegaTwo_spec.1.1.1 _ hd _ hi
  obtain ⟨_,l⟩ := cut_exists V P i
  obtain ⟨_,r⟩ := cut_exists V P (V.succ i)
  obtain ⟨s',_,_,_,_,mt⟩ := mount sys b l r
  intro F ini
  obtain ⟨t',h⟩ := successor s' gen mt ct hd hi hp entry r₀ r₁ ok F ini
  exact ⟨t',h.symm⟩

theorem votes (sys : System V P L T D φ ψ) (gen : Generic (internalOrder sys.iter.orderOn) G)
    (ct : Cut V P d J) (hd : V.mem d V.omegaTwo) (ha : V.mem a V.omegaTwo)
    (hp : V.mem p J) (pa : Bank13B2.Prefix V p a q) (qg : q ∈ G) :
    let N := Cross.graph (cut_order sys.iter.orderOn ct)
    let h := segment_generic sys.iter hd ct gen
    (p ∈ G → ∀ i u, V.atPair p i u → Vote N h i u True) ∧
    (p ∉ G → ∃ i u, V.atPair p i u ∧ ¬V.mem i a ∧ Vote N h i u False) := by
  intro N h
  obtain ⟨p₀,ep⟩ := (ct _).mp hp
  constructor
  · intro pg i u r
    obtain ⟨x,rx⟩ := prefix_exists V p i
    obtain ⟨y,ry⟩ := prefix_exists V p (V.succ i)
    have hi := ep _ ⟨_,r⟩
    obtain ⟨k,l,_⟩ := sys.iter.projections.restrict _ (V.laws.omegaTwo_spec.1.1.1 _ hd _ hi) _ _ p₀ rx
    have yes := (support_test sys gen p₀).mp pg i ⟨_,r⟩ y ry
    simpa only [yes] using vote sys gen ct hd hi p₀ r rx ry (gen.weaker _ pg _ ⟨p₀,k,l⟩)
  intro ng
  obtain ⟨i,u,x,y,hi,r,rx,k,ry,n⟩ := first_drop sys gen (ord_mem V.laws.omegaTwo_spec.1.1 hd) p₀ ep ng
  refine ⟨i,u,r,not_before sys.iter gen ha pa qg ry n,?_⟩
  simpa only [n] using vote sys gen ct hd hi p₀ r rx ry k

end IU13B1.Prior
