import IU13BPriorReached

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

include mt in
theorem unique_pulse [Countable V.obj] (N : Presentation (tripleOrder stock))
    (w : Pulse s₀ g stock N z' g) :
    Z' = s₀.active g stock := by
  obtain ⟨_,b⟩ := quotient_set (checkInclusion s₀.site (s₀.before g)) R Q a
    (filter_mem s₀.site (s₀.before g)) (fun _ i => (s₀.before g).valid _ i)
  obtain ⟨_,l⟩ := link_exists s₀ g stock b N
  obtain ⟨_,_,_,_,_,y,_⟩ := mt.evaluated g stock
  have p := recombine s₀ g stock z' b l g N w
  have q := slot_pull s₀ g stock y b mt l
  obtain ⟨_,_,u⟩ := (correspondence s₀ g stock b N mt l).2 (slot_generic s₀ g stock y b mt l)
  exact (u _ ⟨z',p.trans q.symm⟩).trans (u _ ⟨y,rfl⟩).symm
variable {a' P' L' T' D' Q' R' X₀ Y₃ U₃ H₃ p₃ q₃ : V'.obj}
    {G' G₃ : Set V'.obj}
    (s₃ : Cross.Stage V' P' L' T' D' Q' R' a')
    (g₃ : Generic (internalOrder s₃.it.orderOn) G₃)
    (stock₃ : Stock (s₃.world g₃))
    (mt₃ : Mounted s₃ X₀ Y₃ U₃ H₃)
    (l' : Inclusion (s₀.world g) (s₃.world g₃)) (ont : Function.Surjective l'.j)
    (N : Presentation (tripleOrder stock)) (N' : Presentation (tripleOrder stock₃))
variable {G₁ : Set V.obj}


include mt₃ in
theorem from_coupling [Countable V'.obj]
    (h : Generic (internalOrder s₀.it.orderOn) G₁)
    (cp : Coupled s₀ g stock s₃ g₃ stock₃ l' N N' h g₃) :
    segment V G Q = segment V G₁ Q ∧
    ∀ x, V.mem x R → (x ∈ G₁ ↔ ∃ y ∈ segment V G Q, Bank13B2.Prefix V x a y ∧
      ∀ u, V.atPair x a u → l'.j ((s₀.before g).name u) ∈ s₃.active g₃ stock₃) := by
  obtain ⟨_,_,z,w₀,w₁,_⟩ := cp
  have v := unique_pulse s₃ g₃ stock₃ mt₃ z N' w₁
  refine ⟨w₀.1,?_⟩
  intro x i
  rw [←v]
  exact (w₀.2.1 x i).trans (exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ => (projected_iff l' _).symm)

end IU13B1.Prior
