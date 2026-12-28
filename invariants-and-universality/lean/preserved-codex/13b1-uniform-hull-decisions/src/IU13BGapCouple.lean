import IU13BGapCofinal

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

variable {α γ δ ι : V.obj}
variable (bk : ReadBack (Cross.graph ordr) (Cross.graph other).carrier W t j A₁ U₁ f₁ ι α γ δ)
    (col : Collapse V H₁ A₁ U₁ f₁ l₁)
    (z' : Generic (internalOrder ordr) Z) (g : Generic (internalOrder other) G)
    (pr : Projections V P' L') (qg : q ∈ G)

include src trn top proj bk col z' g pr qg in
theorem couple_here (iw : V.mem i W)
    (left : Fit (Cross.graph ordr) (Cross.graph other) g A W β i Z)
    (right : Fit (Cross.graph other) (Cross.graph ordr) z' A₁ t γ (V.app j i) G) :
    JoinedAt ordr other A W f j d K A₁ t f₁ ι α q i Z G := by
  obtain ⟨Q,ct⟩ := cut_exists V P i
  obtain ⟨Q',ct'⟩ := cut_exists V P' (V.app j i)
  have od := ord_mem V.laws.omegaTwo_spec.1.1 top
  have ot := ord_mem V.laws.omegaOne_spec.1.1 src.spine.short
  have it := (src.spine.onto.1.2 _ iw).1
  have id := ((src.spine.coords _).mp iw).2.1
  have k := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _
    (V.laws.omegaOne_spec.1.1.1 _ src.spine.short _ it)
  have z₀ := cut_generic ordr proj (V.laws.omegaTwo_spec.1.1.1 _ top _ id) ct z'
  have g₀ := cut_generic other pr k ct' g
  obtain ⟨ξ,h⟩ := name_chart (Cross.graph (cut_order other ct')) od trn.space
    (Cross.graph ordr).carrier W f j
  obtain ⟨η,l⟩ := name_chart (Cross.graph (cut_order ordr ct)) ot bk.prod
    (Cross.graph other).carrier t f₁ ι
  refine ⟨Q,Q',ct,ct',ξ,η,h,l,z₀,g₀,?_,(localize ordr other src trn od ct ct' (ord_mem od id)
    (ord_mem ot it) (od.1 _ id) (index_before src.spine iw) h g g₀ rfl rfl).mp left,?_⟩
  · intro x e
    have r := pr.restrict _ k _ _ (g.valid _ qg) e
    exact ⟨g.weaker _ qg x ⟨g.valid _ qg,r.1,r.2.1⟩,(ct' _).mpr ⟨r.1,prefix_early e⟩⟩
  intro p mp pa ep
  have r := back_segment ordr bk col ct (ord_mem od id) ot (ord_mem ot it) (ot.1 _ it)
    (inverse_before src.spine bk.rev iw) z' z₀ rfl l ep
  have v := (ct' _).mpr ⟨((Cross.graph other).valid _).mp mp,ep⟩
  exact r.trans ((right _ mp pa ep).trans (and_iff_left v).symm)

theorem first_fit {g₀ : Generic Ω' G} (a₀ : FirstCut M B₀ (G := G) g₀ Z A W β a) :
    Fit M B₀ g₀ A W β (V.succ a) Z :=
  fun _ _ pa e => (a₀ _ e).trans (and_iff_right pa)

end IU13B1.Gap
