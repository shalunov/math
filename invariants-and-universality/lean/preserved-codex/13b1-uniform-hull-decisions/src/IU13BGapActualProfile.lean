import IU13BGapCombine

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

open IU13B1.BranchLift
variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (stock : Stock (s₀.world g))
variable {Y₀ A₂ h₂ p₂ : (s₀.world g).obj}
  (k₀ : Cut V P d J) (dd : V.mem d V.omegaTwo) (ai : V.mem a d)
  (car : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (mt : Mounted s₀ X Y U H)
variable {P₂ L₂ T₂ D₂ f₂ : (s₀.world g).obj} {φ' ψ' : Formula}


variable {Z₂ : Set (s₀.world g).obj}
  (z₂ : Generic (internalOrder (tail_order _ (cut_order s₀.it.orderOn k₀) car)) Z₂)

include sys dd ai k₀ car in
theorem profile [Countable V.obj] (cf : V.Cofinality V.omegaOne d)
    {A' W₀ c' t' j' : (s₀.world g).obj} :
    let M := s₀.world g
    let e := checkInclusion s₀.site (s₀.before g)
    let o := tail_order e (cut_order s₀.it.orderOn k₀) car
    let B := Cross.graph o
    Spine M A' (e.j a) (e.j d) W₀ t' j' →
    ClosedNext M A' →
    Lifts M B.carrier B.edges A' →
    Reading.Master M B.carrier B.edges A' c' →
    (∀ {Z}, ∀ z : Generic (internalOrder o) Z, c' ∈ Z →
      ∃ η, Rows B z B.carrier A' W₀ η = Reading.Trace M A' Z) →
    ProfileAt o A' W₀ c' (e.j a) (e.j d) := by
  intro M e o B sp cn lp mc reads
  have pres := Rise.omega_one sys (.inl s₀.here) s₀.left s₀.site (s₀.before g)
  have small := strict_sup e pres dd cf (fun _ u => ((sp.coords _).mp u).2.1) sp.small
  refine ⟨prior_small sys s₀ g dd,lift_limit e (no_last cf dd),small,cn,
    quotient_projections s₀ g k₀ dd ai car,long_entries sys s₀ g k₀ dd ai car,?_,mc,
    fun _ h => long_windows sys s₀ g k₀ dd ai car lp (strengthened o B mc h),reads⟩
  intro q h
  obtain ⟨q,vp,rfl⟩ := (car _).mp h
  exact (early_iff e).mpr (((k₀ _).mp vp.1).2)

end IU13B1.Gap
