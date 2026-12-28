import IU13BGapBackHits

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


variable {α γ δ ι η ρ' : V.obj}

variable (sys : System V P L T D φ ψ) (ct : Cut V P t J)
    (nx : Next (Cross.graph (cut_order sys.iter.orderOn ct)) A U W D₁ t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)

    (sp : Spine V A a d W t j)
local notation "Nₛ" => Cross.graph (cut_order sys.iter.orderOn ct)
variable (bk : ReadBack M (Cross.graph (cut_order sys.iter.orderOn ct)).carrier W t j A₁ U₁ f₁ ι α γ δ)
    (z : Generic Ω Z)

variable (lim : NoLast V t) (time : Timely V J L A₁ q t)
    (ap : Approaches (cut_order sys.iter.orderOn ct) A₁ t q (Rows M z (Cross.graph
      (cut_order sys.iter.orderOn ct)).carrier A₁ t γ))


include nx sp ap in
theorem back_earlier
    (mc : Reading.Master V (Nₛ).carrier (Nₛ).edges A₁ q)
    (wt : ∀ i, V.mem i t → Window (cut_order sys.iter.orderOn ct) A₁ q i) :
    EarlierFilters V J L t A₁ (Rows M z (Nₛ).carrier A₁ t γ) := by
  have top := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ sp.short
  have o := ord_mem V.laws.omegaTwo_spec.1.1 top
  intro k kt Q ck
  obtain ⟨G,g,m,a⟩ := approximates _ (cut_projection sys.iter o ct)
    (V.laws.omegaTwo_spec.1.1.1 _ top) ap kt
  refine local_view sys ct nx sp z g mc wt m kt ?_ ck
  intro p e
  constructor
  · intro h
    exact ⟨h.1,(a _ h.1 (((Nₛ).valid _).mp h.2.1) e).mp h⟩
  rintro ⟨pa,pg⟩
  exact (a _ pa (g.valid _ pg) e).mpr pg

include nx sp ap in
theorem back_contains (pa : V.mem p A₁) (mp : V.mem p J)
    (le : V.atPair L q p) :
    ∀ i, V.mem i W → ∀ x, Bank13B2.Prefix V p (V.app j i) x → x ∈ (Rows M z (Nₛ).carrier A₁ t γ) := by
  have top := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ sp.short
  have o := ord_mem V.laws.omegaTwo_spec.1.1 top
  have sub := V.laws.omegaTwo_spec.1.1.1 _ top
  have pr := cut_projection sys.iter o ct
  intro i iw x e
  have kt := (sp.onto.1.2 _ iw).1
  obtain ⟨G,g,m,a⟩ := approximates _ pr sub ap kt
  have pg := g.weaker _ m _ ⟨g.valid _ m,mp,le⟩
  have r := pr.restrict _ (sub _ kt) _ _ mp e
  exact (a _ (nx.data.closed _ _ _ pa (nx.data.coords _ kt) e) r.1 (prefix_early e)).mpr
    (g.weaker _ pg _ ⟨mp,r.1,r.2.1⟩)

end IU13B1.Gap
