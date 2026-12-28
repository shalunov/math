import IU13BGapInduced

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


theorem project_filter (ordr : OrderOn V P L) (pr : Projections V P L) (cls : Reading.ClosedPrefixes V A)
    (h : Reading.LocalFilter V (Cross.graph ordr).carrier (Cross.graph ordr).edges A G)
    (kt : V.mem k V.omegaTwo) (ka : V.mem k A) (ct : Cut V P k Q)
    (hits : Reading.Hits V Q L A (segment V G Q)) :
    Reading.LocalFilter V Q L A (segment V G Q) := by
  let M := Cross.graph ordr
  have project' (p) (pg : p ∈ G) (x) (px : Bank13B2.Prefix V p k x) :
      x ∈ segment V G Q := by
    obtain ⟨a,b⟩ := h.inside _ pg
    have m := (M.valid _).mp b
    have r := pr.restrict k kt _ _ m px
    exact ⟨h.weak _ pg _ (cls _ _ _ a ka px) ((M.valid _).mpr r.1)
      ((M.edge _ _).mpr ⟨m,r.1,r.2.1⟩),(ct _).mpr ⟨r.1,prefix_early px⟩⟩
  obtain ⟨p,hp⟩ := h.inhabited
  obtain ⟨x,px⟩ := prefix_exists V p k
  refine ⟨fun _ m => ⟨(h.inside _ m.1).1,m.2⟩,⟨_,project' _ hp _ px⟩,?_,?_,hits⟩
  · intro p g q a m l
    have w := ((ct _).mp m).1
    exact ⟨h.weak _ g.1 _ a ((M.valid _).mpr w)
      ((M.edge _ _).mpr ⟨((ct _).mp g.2).1,w,l⟩),m⟩
  intro p mp q mq
  obtain ⟨r,rg,u,v⟩ := h.directed _ mp.1 _ mq.1
  obtain ⟨y,ry⟩ := prefix_exists V r k
  have b := (pr.restrict _ kt _ _ ((M.valid _).mp (h.inside _ rg).2) ry).2.2.1
  obtain ⟨u₀,u₁⟩ := (ct _).mp mp.2
  obtain ⟨v₀,v₁⟩ := (ct _).mp mq.2
  exact ⟨_,project' _ rg _ ry,b _ u₀ u₁ ((M.edge _ _).mp u).2.2,b _ v₀ v₁ ((M.edge _ _).mp v).2.2⟩

end IU13B1.Gap
