import IU13BGapExtend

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


theorem window [Countable V.obj] (ordr : OrderOn V P L) (pro : Projections V P L)
    (ii : V.mem i V.omegaTwo) (proj : RetractAt V P L i)
    (pull : Lifts V P L A) (h : Reading.Master V P L A p) : Window ordr A p i := by
  intro Q ct q r
  have m := prefix_master ordr proj ct pull h r
  refine ⟨m,?_,?_⟩
  · intro G g pg
    have t := (meeting_iff (cut_order ordr ct)).mpr
      (Bank13B2.project pro ii ct ((meeting_iff ordr).mp g))
    have b : q ∈ segment V G Q :=
      ⟨g.weaker _ pg _ ⟨h.1,((ct _).mp m.1).1,(proj _ _ h.1 r).2.1⟩,m.1⟩
    exact ⟨t,b,visited _ m t b⟩
  intro Z z qz
  obtain ⟨G,g,l,u⟩ := enlarge ordr pro ii ct z h.1 r qz
  exact ⟨visited _ m z qz,_,g,l,u,visited _ h g u⟩


end IU13B1.Gap
