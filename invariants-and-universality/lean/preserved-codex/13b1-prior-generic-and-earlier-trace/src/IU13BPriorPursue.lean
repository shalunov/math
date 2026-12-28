import IU13BPriorSetActive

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

variable {a' P' L' T' D' Q' R' X₀ Y₃ U₃ H₃ p₃ q₃ : V'.obj}
    {G' G₃ : Set V'.obj}
    (s₃ : Cross.Stage V' P' L' T' D' Q' R' a')
    (g₃ : Generic (internalOrder s₃.it.orderOn) G₃)
    (stock₃ : Stock (s₃.world g₃))
    (mt₃ : Mounted s₃ X₀ Y₃ U₃ H₃)
    (l' : Inclusion (s₀.world g) (s₃.world g₃)) (ont : Function.Surjective l'.j)
    (N : Presentation (tripleOrder stock)) (N' : Presentation (tripleOrder stock₃))
variable {G₁ : Set V.obj}


include sys mt mt₃ ont in
theorem pursue [Countable V.obj] [Countable V'.obj]
    (v : Viable V P a (segment V G Q) p)
    (take : ∀ u, V.atPair p a u → l'.j ((s₀.before g).name u) ∈ s₃.active g₃ stock₃) :
    ∃ G₁, ∃ h : Generic (internalOrder s₀.it.orderOn) G₁,
      p ∈ G₁ ∧ Coupled s₀ g stock s₃ g₃ stock₃ l' N N' h g₃ := by
  obtain ⟨_,b⟩ := quotient_set (checkInclusion s₃.site (s₃.before g₃)) R' Q' a'
    (filter_mem s₃.site (s₃.before g₃)) (fun _ i => (s₃.before g₃).valid _ i)
  obtain ⟨ρ',lk'⟩ := link_exists s₃ g₃ stock₃ b N'
  obtain ⟨_,_,_,_,_,z,_⟩ := mt₃.evaluated g₃ stock₃
  have pu := fire s₃ g₃ stock₃ mt₃ z b lk' N' g₃ rfl (slot_pull s₃ g₃ stock₃ z b mt₃ lk')
  obtain ⟨i,onto,_,right⟩ := invert l' ont
  let Y := projected i (s₃.active g₃ stock₃)
  have yf : projected l' Y = s₃.active g₃ stock₃ := by
    ext x
    constructor
    · rintro ⟨_,⟨p,h,rfl⟩,rfl⟩
      rwa [right]
    exact fun h => ⟨_,⟨_,h,rfl⟩,right x⟩
  have yz := onto_generic i onto stock z
  have take' (u) (m : V.atPair p a u) : (s₀.before g).name u ∈ Y := by
    apply (projected_iff l' _).mp
    rw [yf]
    exact take _ m
  obtain ⟨G₁,h,pg,pu'⟩ := under sys s₀ g stock mt yz N v take'
  have xp : ∃ t : Generic (tripleOrder stock₃) (projected l' Y), Pulse s₃ g₃ stock₃ N' t g₃ := by
    rw [yf]
    exact ⟨z,pu⟩
  obtain ⟨t',v'⟩ := xp
  exact ⟨G₁,h,pg,couple s₀ g stock yz s₃ g₃ stock₃ l' ont N N' t' pu' v'⟩

end IU13B1.Prior
