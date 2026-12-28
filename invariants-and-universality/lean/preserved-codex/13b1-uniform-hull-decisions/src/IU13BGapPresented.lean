import IU13BGapFilter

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


theorem present_filter (ordr : OrderOn V P L) (M : Presentation (internalOrder ordr))
    (h : Reading.LocalFilter V P L A G) : Reading.LocalFilter V M.carrier M.edges A G := by
  refine ⟨fun _ m => ⟨(h.inside _ m).1,(M.valid _).mpr (h.inside _ m).2⟩,
    h.inhabited,?_,?_,?_⟩
  · intro p g q a m le
    exact h.weak _ g _ a ((M.valid _).mp m) ((M.edge _ _).mp le).2.2
  · intro p g q l
    obtain ⟨r,m,u,v⟩ := h.directed _ g _ l
    have t := (h.inside _ m).2
    exact ⟨_,m,(M.edge _ _).mpr ⟨t,(h.inside _ g).2,u⟩,(M.edge _ _).mpr ⟨t,(h.inside _ l).2,v⟩⟩
  intro D a d
  apply h.meets _ a
  refine ⟨fun _ m => (M.valid _).mp (d.1 _ m),?_⟩
  intro p mp
  obtain ⟨q,l,y⟩ := d.2 _ ((M.valid _).mpr mp)
  exact ⟨_,l,((M.edge _ _).mp y).2.2⟩

end IU13B1.Gap
