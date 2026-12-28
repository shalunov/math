import IU13BGapLimitMatches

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

def JoinedAt (ordr : OrderOn V P L) (other : OrderOn V P' L')
    (A W f j d K A₁ t f₁ ι α q i : V.obj) (Z Y : Set V.obj) :=
  ∃ Q Q', ∃ ct : Cut V P i Q, ∃ ct' : Cut V P' (V.app j i) Q',
    let M := Cross.graph ordr
    let N := Cross.graph other
    let m := Cross.graph (cut_order ordr ct)
    let n := Cross.graph (cut_order other ct')
    ∃ ξ η, Named n M.carrier W f j d K ξ ∧ Named m N.carrier t f₁ ι t α η ∧
      ∃ z : Generic (internalOrder (cut_order ordr ct)) (segment V Z Q),
      ∃ g : Generic (internalOrder (cut_order other ct')) (segment V Y Q'),
        (∀ p, Bank13B2.Prefix V q (V.app j i) p → p ∈ segment V Y Q') ∧
        Fit M n g A W ξ i (segment V Z Q) ∧
        Fit N m z A₁ t η (V.app j i) (segment V Y Q')

def Align (M : Presentation Ω) (other : OrderOn V P' L')
    (A W β j A₁ q i : V.obj) (Z Y F : Set V.obj) :=
  ∃ G, ∃ g : Generic (internalOrder other) G, q ∈ G ∧
    Fit M (Cross.graph other) g A W β i Z ∧
    ∀ p, V.mem p P' → early V p (V.app j i) →
      (p ∈ Y ↔ p ∈ G) ∧ (V.mem p A₁ → (p ∈ F ↔ p ∈ G))

include src trn top in
theorem align [Countable V.obj] (bk : ReadBack (Cross.graph ordr) (Cross.graph other).carrier W t j A₁ U₁ f₁ ι α γ δ)
    (col : Collapse V H₁ A₁ U₁ f₁ l₁)
    (z' : Generic (internalOrder ordr) Z)
    (pr : Projections V P' L') (mp : V.mem q P') (iw : V.mem i W)
    (w : JoinedAt ordr other A W f j d K A₁ t f₁ ι α q i Z G₀) :
    Align (Cross.graph ordr) other A W β j A₁ q i Z G₀
      (Rows (Cross.graph ordr) z' (Cross.graph other).carrier A₁ t γ) := by
  obtain ⟨Q,Q',ct,ct',ξ,η,l,l',z₀,g',pre,fit,back⟩ := w
  obtain ⟨x,hx⟩ := prefix_exists V q (V.app j i)
  have od := ord_mem V.laws.omegaTwo_spec.1.1 top
  have ot := ord_mem V.laws.omegaOne_spec.1.1 src.spine.short
  have it := (src.spine.onto.1.2 _ iw).1
  have id := ((src.spine.coords _).mp iw).2.1
  have k := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _
    (V.laws.omegaOne_spec.1.1.1 _ src.spine.short _ it)
  obtain ⟨G,g,e,m⟩ := enlarge other pr k ct' g' mp hx (pre _ hx)
  refine ⟨G,g,m,(localize ordr other src trn od ct ct' (ord_mem od id)
    (ord_mem ot it) (od.1 _ id) (index_before src.spine iw) l g g' rfl e).mpr fit,?_⟩
  intro p mp' ep
  have a := (ct' _).mpr ⟨mp',ep⟩
  have eq : p ∈ G ↔ p ∈ segment V G₀ Q' := by
    rw [←e]
    exact (and_iff_left a).symm
  refine ⟨(and_iff_left a).symm.trans eq.symm,?_⟩
  intro pa
  have h := back_segment ordr bk col ct (ord_mem od id) ot (ord_mem ot it)
    (ot.1 _ it) (inverse_before src.spine bk.rev iw) z' z₀ rfl l' ep
  exact h.symm.trans ((back p (((Cross.graph other).valid _).mpr mp') pa ep).trans eq.symm)

end IU13B1.Gap
