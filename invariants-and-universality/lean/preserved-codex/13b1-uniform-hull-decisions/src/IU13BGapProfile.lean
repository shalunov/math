import IU13BGapJoint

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


structure ProfileAt (ordr : OrderOn V P L) (A W c a d : V.obj) : Prop where
  small : V.mem d V.omegaTwo
  limit : NoLast V d
  sup : V.mem (V.sUnion W) d
  next : ClosedNext V A
  proj : Projections V P L
  byEntries : ByEntries ordr
  shape : ∀ q, V.mem q P → early V q d
  master : Reading.Master V (Cross.graph ordr).carrier (Cross.graph ordr).edges A c
  windows : ∀ y, Refines (internalOrder ordr) y c →
    ∀ i, V.mem i d → ¬V.mem i a → Window ordr A y i
  reads : ∀ {Z}, ∀ z : Generic (internalOrder ordr) Z, c ∈ Z →
      ∃ η, Rows (Cross.graph ordr) z (Cross.graph ordr).carrier A W η = Reading.Trace V A Z

variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (ordr : OrderOn V P L) (other : OrderOn V P' L')
variable (src : Source (Cross.graph ordr) a d p τ H A U f b π s r v X Y Z₀ W t j l₀)

variable {φ' ψ' : Formula} (sys : System V P' L' T' D' φ' ψ')
    (c' : Cut V P' t J)
    (trn : Translation (Cross.graph ordr) (Cross.graph (cut_order sys.iter.orderOn c'))
      d A U f b π v W j K β μ R S D T σ)

include src trn in
theorem grid_at [Countable V.obj] (profile : ProfileAt ordr A W c a d)
    (le : Refines (internalOrder ordr) y c) (mp : V.mem p' J)
    (wt : ∀ k, V.mem k t → Window (cut_order sys.iter.orderOn c') A₁ p' k) :
    Grids ordr (cut_order sys.iter.orderOn c') A W f j a d t K β A₁ y p' τ σ := by
  have o := ord_mem V.laws.omegaTwo_spec.1.1 profile.small
  have ht := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ src.spine.short
  have u := cut_projection sys.iter (ord_mem V.laws.omegaTwo_spec.1.1 ht) c'
  exact grids ordr _ src trn o profile.small profile.next profile.limit profile.proj
    (profile.windows y le) wt (fun z m => profile.reads z (z.weaker _ m _ le)) u
    profile.byEntries (short_entries sys c' ht) profile.sup mp (fun _ h => ((c' _).mp h).2)
    (strengthened ordr _ profile.master le) profile.shape

end IU13B1.Gap
