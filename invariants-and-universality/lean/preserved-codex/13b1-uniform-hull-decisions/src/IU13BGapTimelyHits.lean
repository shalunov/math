import IU13BGapBeforeLimit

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


def Approaches (ordr : OrderOn V P L) (A t q : V.obj) (F : Set V.obj) :=
  ∀ i, V.mem i t → ∃ G, Generic (internalOrder ordr) G ∧ q ∈ G ∧
    ∀ x ∈ G, early V x i → ∀ k, V.mem k t →
      ∃ Z, Generic (internalOrder ordr) Z ∧ q ∈ Z ∧ x ∈ Z ∧
        ∀ p, V.mem p A → V.mem p P → early V p k → (p ∈ F ↔ p ∈ Z)


variable (ordr : OrderOn V P L) (pr : Projections V P L) (sub : V.sub t V.omegaTwo)
    (ih : Approaches ordr A t q G)

include ih pr sub in
theorem approximates (kt : V.mem k t) :
    ∃ Z, Generic (internalOrder ordr) Z ∧ q ∈ Z ∧
        ∀ p, V.mem p A → V.mem p P → early V p k → (p ∈ G ↔ p ∈ Z) := by
  obtain ⟨Z,z,qz,w⟩ := ih _ kt
  obtain ⟨x,l⟩ := prefix_exists V q k
  have m := z.valid _ qz
  have r := pr.restrict _ (sub _ kt) _ _ m l
  have e := z.weaker _ qz _ ⟨m,r.1,r.2.1⟩
  obtain ⟨Y,y,a,_,t₀⟩ := w _ e (prefix_early l) _ kt
  exact ⟨Y,y,a,t₀⟩

include ih pr sub in
theorem timely_hits (instant : Timely V P L A q t)
    (cls : Reading.ClosedPrefixes V A) (all : V.sub t A)
    (up : ∀ p, V.mem p A → V.mem p P →
      (∀ i, V.mem i t → ∀ x, Bank13B2.Prefix V p i x → x ∈ G) → p ∈ G) :
    Reading.Hits V P L A G := by
  intro B b h
  obtain ⟨i,it,ok⟩ := instant _ b h
  obtain ⟨Z,z,qz,w⟩ := ih _ it
  obtain ⟨r,m,x,d,xp,e,rx,db,da,guard'⟩ := find_early ordr ok z qz
  have xz := z.weaker _ m _ ⟨z.valid _ m,xp,rx⟩
  have dp := h.1 _ db
  refine ⟨d,up d da dp ?_,da,db⟩
  intro k kt y above
  obtain ⟨H,g,qh,xh,test⟩ := w _ xz e _ kt
  obtain ⟨s,j,v,u⟩ := g.directed _ qh _ xh
  have dh := g.weaker _ j d ⟨g.valid _ j,dp,guard' _ (g.valid _ j) v.2.2 u.2.2⟩
  have f₀ := pr.restrict _ (sub _ kt) _ _ dp above
  exact (test _ (cls _ _ _ da (all _ kt) above) f₀.1 (prefix_early above)).mpr
    (g.weaker _ dh _ ⟨dp,f₀.1,f₀.2.1⟩)

end IU13B1.Gap
