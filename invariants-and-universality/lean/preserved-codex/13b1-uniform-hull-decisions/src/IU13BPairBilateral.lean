import IU13BPairShortReads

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

def Bilateral (M : Presentation Ω) (N : Presentation Ω') (z : Generic Ω Z) (g : Generic Ω' G)
    (A W β A₁ t γ j i : V.obj) :=
  Fit M N g A W β i Z ∧ Fit N M z A₁ t γ (V.app j i) G

include src trn top proj bk col z' g pr qg in
theorem joined_iff (iw : V.mem i W) :
    JoinedAt ordr other A W f j d K A₁ t f₁ ι α q i Z G ↔
      Bilateral (Cross.graph ordr) (Cross.graph other) z' g A W β A₁ t γ j i := by
  refine ⟨?_,fun h => couple_here ordr other src trn top proj bk col z' g pr qg iw h.1 h.2⟩
  rintro ⟨Q,Q',h,k,ξ,η,a',b',s₁,g',_,fit,back⟩
  have od := ord_mem V.laws.omegaTwo_spec.1.1 top
  have ot := ord_mem V.laws.omegaOne_spec.1.1 src.spine.short
  have it := (src.spine.onto.1.2 _ iw).1
  have id := ((src.spine.coords _).mp iw).2.1
  refine ⟨(localize ordr other src trn od h k (ord_mem od id)
    (ord_mem ot it) (od.1 _ id) (index_before src.spine iw) a' g g' rfl rfl).mpr fit,?_⟩
  intro p m ma ep
  have r := back_segment ordr bk col h (ord_mem od id) ot (ord_mem ot it) (ot.1 _ it)
    (inverse_before src.spine bk.rev iw) z' s₁ rfl b' ep
  have v := (k _).mpr ⟨((Cross.graph other).valid _).mp m,ep⟩
  exact r.symm.trans ((back _ m ma ep).trans (and_iff_left v))

theorem below {z₀ : Generic Ω Z} {g₀ : Generic Ω' G}
    (sp : Spine V A a d W t j) (od : V.Ordinal d) (iw : V.mem i W)
    (kw : V.mem k W) (ik : V.mem i k)
    (h : Bilateral M B₀ z₀ g₀ A W β A₁ t γ j k) :
    Bilateral M B₀ z₀ g₀ A W β A₁ t γ j i := by
  have lk := (sp.order _ _ iw kw).mpr ik
  have ok := ord_mem od ((sp.coords _).mp kw).2.1
  have o := ord_mem (ord_mem V.laws.omegaOne_spec.1.1 sp.short) (sp.onto.1.2 _ kw).1
  exact ⟨fun _ m' a' l => h.1 _ m' a' (early_mono (ok.1 _ ik) l),
    fun _ m' a' l => h.2 _ m' a' (early_mono (o.1 _ lk) l)⟩

end IU13B1.PairedCuts
