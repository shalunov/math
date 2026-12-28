import IU13BGapRealized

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

variable (od : V.Ordinal d) (top : V.mem d V.omegaTwo) (next : ClosedNext V A)
   (lim : NoLast V d)
   (pro : Projections V P L)
   (ws : ∀ i, V.mem i d → ¬V.mem i a → Window ordr A c i)
   (wt : ∀ k, V.mem k t → Window other A₁ p' k)
   (wf : ∀ {Z}, ∀ z : Generic (internalOrder ordr) Z, c ∈ Z →
      ∃ η, Rows (Cross.graph ordr) z (Cross.graph ordr).carrier A W η = Reading.Trace V A Z)

variable (wp : Projections V P' L') (left : ByEntries ordr) (right : ByEntries other)
   (bound : V.mem (V.sUnion W) d) (mc : V.mem c P) (mp : V.mem p' P')
   (esh : ∀ q, V.mem q P' → early V q t)

def ArrayPair (ordr : OrderOn V P L) (other : OrderOn V P' L')
    (W t c p' j : V.obj) :=
  ∃ z h u, Bank13B2.Prefix V c (V.sUnion W) z ∧
    Realized ordr W z h ∧ Realized other t p' u ∧
    ∀ i, V.mem i W → Bank13B2.Prefix V c i (V.app h i) ∧
      Bank13B2.Prefix V p' (V.app j i) (V.app u (V.app j i)) ∧
      ∀ k, V.mem k W → V.mem i k →
        Bank13B2.Prefix V (V.app h k) i (V.app h i) ∧ V.atPair L (V.app h k) (V.app h i) ∧
        Bank13B2.Prefix V (V.app u (V.app j k)) (V.app j i) (V.app u (V.app j i)) ∧
          V.atPair L' (V.app u (V.app j k)) (V.app u (V.app j i))

include src top next lim pro wp left right bound mc mp esh in
theorem make_arrays : ArrayPair ordr other W t c p' j := by
  let sp := src.spine
  have o := V.laws.omegaTwo_spec.1.1
  have h := o.1 _ top _ bound
  have ht := o.1 _ V.laws.omegaTwo_spec.2.1 _ sp.short
  have sw := sup_active sp top lim next src.position
  have wΩ : V.sub W V.omegaTwo := fun _ u => o.1 _ h _ (sw _ u)
  obtain ⟨z,e⟩ := prefix_exists V c (V.sUnion W)
  have zm := (pro.restrict _ h _ _ mc e).1
  obtain ⟨F,fr⟩ := sheets pro zm wΩ
  obtain ⟨Y,yr⟩ := sheets wp mp (o.1 _ ht)
  have ℓ := spine_limit sp top lim next src.position
  have l₀ := Gap.realize ordr pro left wΩ zm fr (fun _ b =>
    (V.laws.union_spec _ _).mp (prefix_early e _ b))
  have r₀ := Gap.realize other wp right (o.1 _ ht) mp yr (fun _ b =>
    ⟨_,ℓ _ (esh _ mp _ b),(V.mem_succ _ _).mpr (.inr rfl)⟩)
  refine ⟨z,F,Y,e,l₀,r₀,?_⟩
  intro i iw
  have mi := (sp.onto.1.2 i iw).1
  refine ⟨(Bank13B2.shorten e ((ord_mem o h).1 _ (sw _ iw))).mp (fr.2 _ iw),yr.2 _ mi,?_⟩
  intro k kw ik
  have l := nested_sheets fr wΩ pro iw kw ((ord_mem o (wΩ _ kw)).1 _ ik)
  have mk := (sp.onto.1.2 _ kw).1
  have s' := (sp.order _ _ iw kw).mpr ik
  exact ⟨l.1,l.2,nested_sheets yr (o.1 _ ht) wp mi mk ((ord_mem o (o.1 _ ht _ mk)).1 _ s')⟩

end IU13B1.Gap
