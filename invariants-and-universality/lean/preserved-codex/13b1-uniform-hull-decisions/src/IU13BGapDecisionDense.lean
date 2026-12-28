import IU13BGapSegments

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

theorem further (o : OrderOn V P L) (m : V.mem q P) (h : Refines (internalOrder o) q x)
    (n : Denies V P L S p x) : Denies V P L S p q :=
  fun y l r => n y l (o.transitive _ _ _ l m h.2.1 r h.2.2)

include src trn top lim next proj in
theorem decision_dense [Countable V.obj] (hp : V.mem p₀ (Cross.graph ordr).carrier) (pa : V.mem p₀ A)
    (u : Decision V P' L' S W p₀ I) : DenseOn V P' L' I := by
  let N := Cross.graph other
  have c₀ := trn.realName.cones
  refine ⟨fun _ h => ((u _).mp h).1,?_⟩
  intro r mr
  obtain ⟨G,g,rg⟩ := IU11121.Forcing.generate (internalOrder other) (p := r) mr
  by_cases z : p₀ ∈ Pull V A S G
  · obtain ⟨_,q,qg,c⟩ := z
    obtain ⟨y,yg,yr,yq⟩ := g.directed _ rg _ qg
    have l := c₀.lower (graph_order N) pa ((N.valid _).mpr (g.valid _ qg))
      ((N.valid _).mpr (g.valid _ yg)) ((N.edge _ _).mpr yq) c
    exact ⟨y,(u _).mpr ⟨g.valid _ yg,.inl l⟩,yr.2.2⟩
  obtain ⟨q,qg,rq⟩ := refuses other g (S := S) (p := p₀) (fun h => z ⟨pa,h⟩)
  rw [Causal.rows src trn g] at z
  have iff₀ := by_segments (β := β) ordr other src next lim top proj g hp pa
  dsimp only at iff₀
  rw [iff₀] at z
  push Not at z
  obtain ⟨i,iw,x,e,bad⟩ := z
  have xa := (long_closed ordr src top proj hp pa iw e).2
  rw [←Causal.rows src trn g] at bad
  obtain ⟨y,yg,ey⟩ := refuses other g (S := S) (p := x) (fun h => bad ⟨xa,h⟩)
  obtain ⟨k,kg,kq,ky⟩ := g.directed _ qg _ yg
  obtain ⟨l,lg,lr,lk⟩ := g.directed _ rg _ kg
  have lm := g.valid _ lg
  exact ⟨l,(u _).mpr ⟨lm,.inr ⟨further other lm (lk.trans kq) rq,i,x,iw,e,
    further other lm (lk.trans ky) ey⟩⟩,lr.2.2⟩

end IU13B1.Gap
