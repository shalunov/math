import IU13BPriorFire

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

include mt z' in
theorem charge [Countable V.obj] (N : Presentation (tripleOrder stock)) :
    ∃ G', ∃ g' : Generic (internalOrder s₀.it.orderOn) G', Pulse s₀ g stock N z' g' := by
  let e := checkInclusion s₀.site (s₀.before g)
  obtain ⟨_,b⟩ := quotient_set e R Q a (filter_mem s₀.site (s₀.before g))
    (fun _ i => (s₀.before g).valid _ i)
  obtain ⟨ρ',l'⟩ := link_exists s₀ g stock b N
  have yc := (correspondence s₀ g stock b N mt l').1 z'
  obtain ⟨I,h,eq,pr⟩ := Tail.reverse (cut_order s₀.it.orderOn s₀.right)
    (cut_projection s₀.it (ord_mem V.laws.omegaTwo_spec.1.1 s₀.next) s₀.right)
    s₀.here (prior_cut s₀) (s₀.before g) e b yc
  obtain ⟨Y,y,rfl⟩ := enlarge_filter s₀.it s₀.next s₀.right h
  have sub : V.sub a (V.succ a) := fun _ t => (V.mem_succ _ _).mpr (Or.inl t)
  refine ⟨_,y,fire s₀ g stock mt z' b l' N y ?_ pr⟩
  exact eq.trans (segment_twice s₀.left s₀.right sub)

include sys mt z' in
theorem under [Countable V.obj] (N : Presentation (tripleOrder stock))
    (v : Viable V P a (segment V G Q) p)
    (accept : ∀ u, V.atPair p a u → (s₀.before g).name u ∈ Z') :
    ∃ G', ∃ g' : Generic (internalOrder s₀.it.orderOn) G', p ∈ G' ∧ Pulse s₀ g stock N z' g' := by
  obtain ⟨Y,y,h⟩ := charge s₀ g stock mt z' N
  obtain ⟨ok,q,m,k⟩ := v
  obtain ⟨x,t₀⟩ := prefix_exists V p (V.succ a)
  have xr := (s₀.right _).mpr ⟨(s₀.it.projections.restrict _ s₀.next _ _ ok t₀).1,prefix_early t₀⟩
  have sub : V.sub a (V.succ a) := fun _ t => (V.mem_succ _ _).mpr (Or.inl t)
  have h' := (h.2.1 _ xr).mpr ⟨q,m,shorten sub t₀ k,fun _ l' => accept _ ((t₀ _).mp l').1⟩
  obtain ⟨_,c⟩ := cut_exists V P (V.succ (V.succ a))
  obtain ⟨s',_,_,_,_,_⟩ := mount sys s₀.next s₀.right c
  obtain ⟨W,w,j,pp⟩ := Tail.through s' y (p := p) ⟨ok,x,⟨h',xr⟩,t₀⟩
  have seg : segment V W Q = segment V Y Q :=
    (segment_twice s₀.left s₀.right sub).symm.trans
      ((congrArg (fun z => segment V z Q) j).trans (segment_twice s₀.left s₀.right sub))
  obtain ⟨_,b⟩ := quotient_set (checkInclusion s₀.site (s₀.before g)) R Q a
    (filter_mem s₀.site (s₀.before g)) (fun _ i => (s₀.before g).valid _ i)
  obtain ⟨ρ',l'⟩ := link_exists s₀ g stock b N
  refine ⟨W,w,pp,fire s₀ g stock mt z' b l' N w (h.1.trans seg.symm) ?_⟩
  rw [j]
  ext x
  constructor
  · intro vx
    obtain ⟨p,⟨ip,_⟩,rfl⟩ := (b _).mp vx.1
    exact (projected_iff _ _).mpr ⟨(h.2.1 _ ip).mpr ((beat s₀ g stock z' b l' ip).mp vx),ip⟩
  rintro ⟨p,⟨py,ip⟩,rfl⟩
  exact (beat s₀ g stock z' b l' ip).mpr ((h.2.1 _ ip).mp py)

end IU13B1.Prior
