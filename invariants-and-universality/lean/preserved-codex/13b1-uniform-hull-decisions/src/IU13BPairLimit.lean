import IU13BPairBilateral

namespace IU13B1.PairedCuts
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


variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (ordr : OrderOn V P L) (other : OrderOn V P' L')
variable (src : Source (Cross.graph ordr) a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (trn : Translation (Cross.graph ordr) (Cross.graph other) d A U f b π v W j K β μ R S D T σ)

    (sh : ∀ x, V.mem x (Cross.graph ordr).carrier → V.mem x A → Hulls.Packet V A d x)
    (next : ClosedNext V A) (lim : NoLast V d) (top : V.mem d V.omegaTwo)
    (proj : Projections V P L)

variable {ι α γ δ η : V.obj}
variable (bk : ReadBack (Cross.graph ordr) (Cross.graph other).carrier W t j A₁ U₁ f₁ ι α γ δ)
    (col : Collapse V H₁ A₁ U₁ f₁ l₁)
    (z' : Generic (internalOrder ordr) Z) (g : Generic (internalOrder other) G)
    (pr : Projections V P' L') (qg : q ∈ G)

variable {ρ' : V.obj}
    (left : ReadsAll ordr A W η) (right : ReadsAll other A₁ t ρ')
    (cl : Reading.ClosedPrefixes V A₁) (al : V.sub t A₁)

include src next lim top proj z' g pr left right cl al in
theorem at_limit (iw : V.mem i W) (li : NoLast V (V.app j i))
    (all : ∀ k, V.mem k W → V.mem k i →
      Bilateral (Cross.graph ordr) (Cross.graph other) z' g A W β A₁ t γ j k) :
    Bilateral (Cross.graph ordr) (Cross.graph other) z' g A W β A₁ t γ j i := by
  have sp := src.spine
  have oi := ord_mem (ord_mem V.laws.omegaTwo_spec.1.1 top) ((sp.coords _).mp iw).2.1
  have ot := ord_mem V.laws.omegaOne_spec.1.1 sp.short
  have it := (sp.onto.1.2 _ iw).1
  have oj := ord_mem ot it
  have cover (x) (w : V.mem x W) (h : V.mem x i) :
      ∃ y, (V.mem y W ∧ V.mem y i) ∧ V.mem x y := by
    have sw := active_next sp top lim next src.position w
    have l := li _ ((sp.order x i w iw).mpr h)
    rw [←spine_next sp top lim next src.position w] at l
    exact ⟨_,⟨sw,(sp.order _ _ sw iw).mp l⟩,(V.mem_succ _ _).mpr (.inr rfl)⟩
  constructor
  · have clos₀ := fun x i y m b w l => long_closed ordr src top proj (p₀ := x) (x := y)
      (i := i) m b w l
    exact (Gap.across z' g (left z') clos₀ (fun k => V.mem k W ∧ V.mem k i)
      (fun _ m => m.1) cover (fun _ m => oi.1 _ m.2)).mpr (fun _ m => (all _ m.1 m.2).1)
  let N := Cross.graph other
  have top₀ := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ sp.short
  have close (x i y) (m : V.mem x N.carrier) (b : V.mem x A₁) (w : V.mem i t)
      (e : Bank13B2.Prefix V x i y) : V.mem y N.carrier ∧ V.mem y A₁ :=
    ⟨(N.valid _).mpr (pr.restrict _ (V.laws.omegaTwo_spec.1.1.1 _ top₀ _ w) _ _
      ((N.valid _).mp m) e).1,cl _ _ _ b (al _ w) e⟩
  refine (Gap.across g z' (right g) close (fun k => V.mem k (V.app j i))
    (ot.1 _ it) (fun x _ h => ⟨_,li x h,(V.mem_succ _ _).mpr (.inr rfl)⟩)
    (fun _ m => oj.1 _ m)).mpr ?_
  intro k l
  obtain ⟨b,w,rfl⟩ := sp.onto.2 _ (ot.1 _ it _ l)
  exact (all b w ((sp.order _ _ w iw).mp l)).2

end IU13B1.PairedCuts
