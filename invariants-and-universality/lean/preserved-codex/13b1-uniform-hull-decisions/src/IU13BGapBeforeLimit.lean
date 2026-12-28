import IU13BGapTimely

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


variable (sys : System V P L T D φ ψ) (ct : Cut V P t J)
    (ht : V.mem t V.omegaTwo) (lim : NoLast V t)


include sys ct ht lim in
theorem before_limit (rd : Rise.Ready V P L A) (pos : V.mem V.empty t)
    (mp : V.mem p J) (pa : V.mem p A) :
    let o := cut_order sys.iter.orderOn ct
    let N := Cross.graph o
    ∃ q, Refines (internalOrder o) q p ∧ Reading.Master V N.carrier N.edges A q ∧
      Timely V J L A q t := by
  intro o N
  obtain ⟨Q,l⟩ := cut_exists V P V.empty
  have x := blank_at sys.iter l
  obtain ⟨b,y,m⟩ := base_works sys.iter A Q l _ x rd.1
  have fits : Rise.Fits V L V.empty b p := by
    refine ⟨V.empty,?_,y⟩
    intro r
    constructor
    · exact fun k => (V.laws.empty_spec _ k).elim
    rintro ⟨_,_,_,_,a⟩
    exact (V.laws.empty_spec _ a).elim
  obtain ⟨q,s,_,u,v⟩ := timely_over sys ct ht lim rd pos rd.1 l m mp pa fits
  exact ⟨q,⟨s.1,mp,u⟩,(master_graph o N).mpr s,v⟩

end IU13B1.Gap
