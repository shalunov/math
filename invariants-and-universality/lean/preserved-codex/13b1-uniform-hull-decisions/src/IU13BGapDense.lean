import IU13BGapAway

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


variable (ordr : OrderOn V P L) (pr : Projections V P L) (gl : ByEntries ordr)
    (sub : V.sub t V.omegaTwo) (lim : NoLast V t) (bound : ∀ p, V.mem p P → early V p t)

include pr gl sub lim bound in
theorem refuse (g : Generic (internalOrder ordr) G) (hp : V.mem p P)
    (rg : r ∈ G) (ng : p ∉ G) :
    ∃ y, V.mem y P ∧ V.atPair L y r ∧ ApartEarlier V P L t y p := by
  have h : ¬ ThroughSupport V G p := fun h => ng (gl.2 g _ hp h)
  unfold ThroughSupport at h
  push Not at h
  obtain ⟨i,i₀,x,u,v⟩ := h
  have l := lim _ (bound _ hp _ i₀)
  obtain ⟨s,sg,f⟩ := away ordr g (pr.restrict _ (sub _ l) _ _ hp u).1 v
  obtain ⟨y,m,j,k⟩ := g.directed _ rg _ sg
  exact ⟨y,g.valid _ m,j.2.2,refine_away ordr (g.valid _ sg) (g.valid _ m) k.2.2 ⟨_,_,l,u,f⟩⟩

include pr gl sub lim bound in
theorem open_dense [Countable V.obj] (hp : V.mem p P) (hq : V.mem q P)
    (k : Distinguishes V P L t p q D) : DenseOn V P L D := by
  refine ⟨fun _ h => ((k _).mp h).1,?_⟩
  intro r mr
  obtain ⟨G,g,rg⟩ := IU11121.Forcing.generate (internalOrder ordr) (p := r) mr
  by_cases h : p ∈ G
  · by_cases v : q ∈ G
    · obtain ⟨x,u,a,b⟩ := g.directed _ h _ v
      obtain ⟨y,m,j,l⟩ := g.directed _ rg _ u
      exact ⟨y,(k _).mpr ⟨g.valid _ m,.inl ⟨(l.trans a).2.2,(l.trans b).2.2⟩⟩,j.2.2⟩
    obtain ⟨y,m,l,u⟩ := refuse ordr pr gl sub lim bound g hq rg v
    exact ⟨y,(k _).mpr ⟨m,.inr (.inr u)⟩,l⟩
  obtain ⟨y,m,l,u⟩ := refuse ordr pr gl sub lim bound g hp rg h
  exact ⟨y,(k _).mpr ⟨m,.inr (.inl u)⟩,l⟩

end IU13B1.Gap
