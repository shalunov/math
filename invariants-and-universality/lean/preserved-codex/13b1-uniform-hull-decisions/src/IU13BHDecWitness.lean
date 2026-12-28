import IU13BHDecViews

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

variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (ordr : OrderOn V P L) (other : OrderOn V P' L')
variable (src : Source (Cross.graph ordr) a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (trn : Translation (Cross.graph ordr) (Cross.graph other) d A U f b π v W j K β μ R S D T σ)
variable {ι α γ δ η f₀ C' : V.obj}

include other in
theorem one_witness (w : ShortViews M other A W β j q A₁ Z G₀)
    (top : V.mem d V.omegaTwo) (sp : Spine V A a d W t j)
    (pr : Projections V P' L') (fixed : UniformAt other A₁ t q)
    (cls : Reading.ClosedPrefixes V A₁) (all : V.sub t A₁)
    (up : ∀ p, V.mem p A₁ → V.mem p P' →
      (∀ i, V.mem i t → ∀ x, Bank13B2.Prefix V p i x → x ∈ G₀) → p ∈ G₀)
    (b' : V.mem B A₁) (h : DenseOn V P' L' B) :
    ∃ c ∈ G₀, V.mem c A₁ ∧ V.mem c B ∧ ∀ k, V.mem k W →
      ∃ Y, ∃ g : Generic (internalOrder other) Y, c ∈ Y ∧ Fit M (Cross.graph other) g A W β k Z := by
  obtain ⟨i,it,u⟩ := fixed _ b' h
  obtain ⟨i',iw,rfl⟩ := sp.onto.2 _ it
  obtain ⟨G,g,m,e,_⟩ := w _ iw
  obtain ⟨c,b,v,take⟩ := u G g m
  have ot := ord_mem V.laws.omegaOne_spec.1.1 sp.short
  have sub := V.laws.omegaTwo_spec.1.1.1 _ (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ sp.short)
  have lift (k) (kw : V.mem k W) :
      (∀ y, Bank13B2.Prefix V c (V.app j k) y → y ∈ G₀) ∧
      ∃ Y, ∃ g : Generic (internalOrder other) Y, c ∈ Y ∧ Fit M (Cross.graph other) g A W β k Z := by
    have kt := (sp.onto.1.2 _ kw).1
    have both : ∃ l, V.mem l W ∧ V.sub (V.app j i') (V.app j l) ∧ V.sub (V.app j k) (V.app j l) := by
      rcases ot.2.2 _ _ it kt with r|r|r
      · exact ⟨_,kw,by rw [r]; exact refl _,refl _⟩
      · exact ⟨_,kw,(ord_mem ot kt).1 _ r,refl _⟩
      exact ⟨_,iw,refl _,(ord_mem ot it).1 _ r⟩
    obtain ⟨l,lw,li,lk⟩ := both
    obtain ⟨Y,y,my,eh,fit⟩ := w _ lw
    have cy := take Y y my (fun _ a p r => (e _ a p r).symm.trans (eh _ a p (early_mono li r)))
    refine ⟨?_,?_⟩
    · intro z pre
      have cp := h.1 _ b
      have cut := pr.restrict _ (sub _ kt) _ _ cp pre
      exact (eh _ (cls _ _ _ v (all _ kt) pre) cut.1 (early_mono lk (prefix_early pre))).mpr
        (y.weaker _ cy _ ⟨cp,cut.1,cut.2.1⟩)
    have kl : V.sub k l := by
      have od := ord_mem V.laws.omegaTwo_spec.1.1 (show V.mem d V.omegaTwo from top)
      rcases od.2.2 _ _ ((sp.coords _).mp kw).2.1 ((sp.coords _).mp lw).2.1 with rfl|less|greater
      · exact refl _
      · exact (ord_mem od ((sp.coords _).mp lw).2.1).1 _ less
      exact (not_self (lk _ ((sp.order _ _ lw kw).mpr greater))).elim
    exact ⟨Y,y,cy,fun _ m a t => fit _ m a (early_mono kl t)⟩
  refine ⟨c,up _ v (h.1 _ b) ?_,v,b,fun _ kw => (lift _ kw).2⟩
  intro n nt
  obtain ⟨k,kw,rfl⟩ := sp.onto.2 _ nt
  exact (lift _ kw).1

end IU13B1.HullDecisions
