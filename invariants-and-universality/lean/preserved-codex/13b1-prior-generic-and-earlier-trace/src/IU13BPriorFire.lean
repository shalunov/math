import IU13BPriorBeat

namespace IU13B1.Prior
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

variable {Z' : Set (s₀.world g).obj} (z' : Generic (tripleOrder stock) Z')
variable {V₀ ρ₀ : (s₀.world g).obj}
  (cv : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) V₀)
  (lk : Link s₀ g stock V₀ ρ₀)

variable {G' : Set V.obj}
include z' cv lk mt in
theorem fire [Countable V.obj] (N : Presentation (tripleOrder stock))
    (g' : Generic (internalOrder s₀.it.orderOn) G')
    (eq : segment V G Q = segment V G' Q)
    (same : Pull (s₀.world g) V₀ ρ₀ Z' =
      projected (checkInclusion s₀.site (s₀.before g)) (segment V G' R)) :
    Pulse s₀ g stock N z' g' := by
  let e := checkInclusion s₀.site (s₀.before g)
  let M := Cross.graph (cut_order s₀.it.orderOn s₀.right)
  let h := segment_generic s₀.it s₀.next s₀.right g'
  let B := Cross.graph (tail_order e (cut_order s₀.it.orderOn s₀.right) cv)
  have sub : V.sub a (V.succ a) := fun _ y => (V.mem_succ _ _).mpr (Or.inl y)
  have eq' := eq.trans (segment_twice s₀.left s₀.right sub).symm
  have z := quotient_generic (cut_order s₀.it.orderOn s₀.right)
    (cut_projection s₀.it (ord_mem V.laws.omegaTwo_spec.1.1 s₀.next) s₀.right)
    s₀.here (prior_cut s₀) s₀.site (s₀.before g) h eq' cv
  obtain ⟨j,c,_,r⟩ := RealRun.below_compose M h s₀.site (s₀.before g) eq'
  obtain ⟨ι,o,b,_,_⟩ := factor_iso M h e j c B z
  obtain ⟨w,u,k,v⟩ := pull_iso B N (link_separates s₀ g stock mt cv lk N) z z' same
  refine ⟨eq,?_,j,c,r,compose w ι,fun x => ?_,fun x => ?_,push_visible _ ι j b v⟩
  · intro p hp
    have t := beat s₀ g stock z' cv lk hp
    rw [same] at t
    exact Iff.trans (show p ∈ G' ↔ p ∈ segment V G' R from (and_iff_left hp).symm)
      (((projected_iff e _).symm).trans t)
  · obtain ⟨y,rfl⟩ := o x
    obtain ⟨l,rfl⟩ := u y
    exact ⟨l,rfl⟩
  exact (congrArg ι.j (k x)).trans (b x)

end IU13B1.Prior
