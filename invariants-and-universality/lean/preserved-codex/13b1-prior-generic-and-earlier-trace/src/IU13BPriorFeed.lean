import IU13BPriorWing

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
include mt in
theorem feed [Countable V.obj] (N : Presentation (tripleOrder stock))
    (g' : Generic (internalOrder s₀.it.orderOn) G')
    (eq : segment V G Q = segment V G' Q) :
    ∃ Z', ∃ z' : Generic (tripleOrder stock) Z',
      Pulse s₀ g stock N z' g' ∧
      ∀ p, p ∈ G' → ∀ u, V.atPair p a u → (s₀.before g).name u ∈ Z' := by
  let e := checkInclusion s₀.site (s₀.before g)
  obtain ⟨_,b⟩ := quotient_set e R Q a (filter_mem s₀.site (s₀.before g))
    (fun _ i => (s₀.before g).valid _ i)
  obtain ⟨ρ',l'⟩ := link_exists s₀ g stock b N
  obtain ⟨F,y,_,pr,r⟩ := rebase s₀ g' mt (s₀.before g) eq stock b l'
  refine ⟨F,y,fire s₀ g stock mt y b l' N g' eq pr,?_⟩
  intro p hp u t
  obtain ⟨x,c⟩ := prefix_exists V p (V.succ a)
  obtain ⟨ok,k,_⟩ := s₀.it.projections.restrict _ s₀.next _ _ (g'.valid _ hp) c
  exact r x ⟨g'.weaker _ hp _ ⟨g'.valid _ hp,ok,k⟩,(s₀.right _).mpr ⟨ok,prefix_early c⟩⟩ u
    ((c _).mpr ⟨t,_,_,rfl,(V.mem_succ _ _).mpr (.inr rfl)⟩)

include mt in
theorem delivered [Countable V.obj] (N : Presentation (tripleOrder stock))
    (v : Viable V P a (segment V G Q) p) :
    ∃ c, Triple stock c ∧ ∀ {Z'}, ∀ _z' : Generic (tripleOrder stock) Z', c ∈ Z' →
      ∀ u, V.atPair p a u → (s₀.before g).name u ∈ Z' := by
  obtain ⟨F,g',q,h⟩ := Tail.through s₀ g v
  obtain ⟨_,y,_,f'⟩ := feed s₀ g stock mt N g' q.symm
  by_cases k : ∃ u, V.atPair p a u
  · obtain ⟨u,l⟩ := k
    refine ⟨_,y.valid _ (f' _ h _ l),?_⟩
    intro Z₁ _ m w r
    obtain rfl := ((s₀.it.conditions _).mp v.1).1.2.1 _ _ _ l r
    exact m
  obtain ⟨c,m⟩ := y.nonempty
  exact ⟨c,y.valid _ m,fun _ _ _ w => (k ⟨_,w⟩).elim⟩

end IU13B1.Prior
