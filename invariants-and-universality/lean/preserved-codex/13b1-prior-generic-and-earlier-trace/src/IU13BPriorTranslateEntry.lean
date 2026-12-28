import IU13BPriorTicketIff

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


variable (base : Inclusion V V') {μ' τ' : V'.obj}
    (co : ∀ x, l'.j ((checkInclusion s₀.site (s₀.before g)).j x) =
      (checkInclusion s₃.site (s₃.before g₃)).j (base.j x))
    (fl : l'.j (filterObj s₀.site (s₀.before g)) = (s₃.before g₃).name μ')

include co fl mt₃ in
theorem translate_entry :
    let E := Later s₃ g₃
    let e := checkInclusion (nextSite s₃) (s₃.after g₃)
    let b := compose base e
    let F := filterObj (nextSite s₃) (s₃.after g₃)
    ∃ X I, Initial E F (e.j a') X ∧ I = interpret E X (e.j μ') ∧
      Visible b I (segment V G Q) ∧
      ∀ u, Triple stock ((s₀.before g).name u) →
        (Causal.Slot E F E.omega (e.j a') I (b.j u) ↔
          l'.j ((s₀.before g).name u) ∈ s₃.active g₃ stock₃) := by
  intro E e b F
  have valid (p) (m : p ∈ segment V' G₃ R') := g₃.valid _ m.1
  have sub : V'.sub a' (V'.succ a') := fun _ m => (V'.mem_succ _ _).mpr (.inl m)
  obtain ⟨ι,w,ini,r⟩ := Causal.align (B₀ := s₃.site) (nextSite s₃) (s₃.after g₃)
    s₃.left valid (s₃.before g₃) (segment_twice s₃.left s₃.right sub)
  let j := compose l' ι
  have eq (x) : j.j ((checkInclusion s₀.site (s₀.before g)).j x) = b.j x :=
    (congrArg ι.j (co x)).trans (w _)
  let I := j.j (filterObj s₀.site (s₀.before g))
  refine ⟨_,I,ini,(congrArg ι.j fl).trans (r _),?_,?_⟩
  · intro y
    refine (j.members _ _).trans ?_
    constructor
    · rintro ⟨v,m,rfl⟩
      obtain ⟨x,t,rfl⟩ := (filter_mem s₀.site (s₀.before g) _).mp m
      exact ⟨_,t,(eq x).symm⟩
    rintro ⟨x,t,rfl⟩
    exact ⟨_,(filter_mem s₀.site (s₀.before g) _).mpr ⟨_,t,rfl⟩,eq _⟩
  intro u h
  have vu : j.j ((s₀.before g).name u) = interpret E I (b.j u) :=
    (congrArg j.j (interpret_name s₀.site (s₀.before g) u).symm).trans
      ((interpret_lift j _ _).trans (congrArg (interpret E I) (eq _)))
  refine (read_active (nextSite s₃) (s₃.after g₃) valid s₃.right ini).trans ?_
  rw [segment_twice s₃.right s₃.right (fun _ m => m)]
  refine Iff.trans ?_ (active_iff s₃ g₃ stock₃ mt₃ ι (triple_up l' stock₃ h)).symm
  refine exists_congr fun _ => and_congr Iff.rfl (exists_congr fun v => and_congr Iff.rfl ?_)
  rw [←r v,←vu]
  rfl

end IU13B1.Prior
