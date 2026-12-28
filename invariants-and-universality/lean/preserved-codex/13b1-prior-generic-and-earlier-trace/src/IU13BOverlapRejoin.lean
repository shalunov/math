import IU13BOverlapShort

namespace IU13B1.Overlap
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


open IU13B1.BranchLift
variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g))
variable {Y₀ V₀ ρ₀ p₀ c₀ : (s₀.world g).obj}
  (k₀ : Cut V P d J) (d₀ : V.mem d V.omegaTwo) (i : V.mem a d)
  (v' : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (v₀ : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) V₀)
  (m : Mounted s₀ X Y U H) (link : Link s₀ g A₀ V₀ ρ₀)
variable {Z' F' : Set (s₀.world g).obj}

include sys m link i d₀ v₀ in
theorem rejoin [Countable V.obj] (p' : V.mem p J) (b' : Bank13B2.Prefix V p (V.succ a) b)
    (y : Generic (tripleOrder A₀) F')
    (b₀ : (checkInclusion s₀.site (s₀.before g)).j b ∈ Pull (s₀.world g) V₀ ρ₀ F') :
    let e := checkInclusion s₀.site (s₀.before g)
    let K := s₀.world g
    ∃ Z, Generic (internalOrder (tail_order e (cut_order s₀.it.orderOn k₀) v')) Z ∧
      e.j p ∈ Z ∧ Pull K V₀ ρ₀ F' = Motion.View K V₀ Z := by
  intro e K
  obtain ⟨N⟩ := triple_presentation A₀
  have yc := (correspondence s₀ g A₀ v₀ N m link).1 y
  obtain ⟨I,h,eq,pr⟩ := Tail.reverse (cut_order s₀.it.orderOn s₀.right)
    (cut_projection s₀.it (ord_mem V.laws.omegaTwo_spec.1.1 s₀.next) s₀.right)
    s₀.here (prior_cut s₀) (s₀.before g) e v₀ yc
  obtain ⟨U,u,rfl⟩ := enlarge_filter s₀.it s₀.next s₀.right h
  obtain ⟨R',j⟩ := cut_exists V P (V.succ (V.succ a))
  obtain ⟨t',_,_,_,_,_⟩ := mount sys s₀.next s₀.right j
  rw [pr] at b₀
  obtain ⟨W,w,uw,pw⟩ := Tail.through t' u (p := p)
    ⟨((k₀ _).mp p').1,b,(projected_iff e _).mp b₀,b'⟩
  rw [←uw] at eq pr
  have o := ord_mem V.laws.omegaTwo_spec.1.1 d₀
  have s₁ : V.sub (V.succ a) d := fun x hx =>
    ((V.mem_succ _ _).mp hx).elim (o.1 _ i _) (fun u => u.symm ▸ i)
  have c : Cut V J a Q := fun _ => ⟨fun j =>
    ⟨cut_inside s₀.left k₀ (o.1 _ i) _ j,((s₀.left _).mp j).2⟩,fun j =>
      (s₀.left _).mpr ⟨((k₀ _).mp j.1).1,j.2⟩⟩
  have sub : V.sub a (V.succ a) := fun _ h => (V.mem_succ _ _).mpr (.inl h)
  have h₀ := quotient_generic (cut_order s₀.it.orderOn k₀) (cut_projection s₀.it o k₀)
    s₀.here c s₀.site (s₀.before g) (segment_generic s₀.it d₀ k₀ w)
    ((eq.trans (segment_twice s₀.left s₀.right sub)).trans
      (segment_twice s₀.left k₀ (o.1 _ i)).symm) v'
  refine ⟨_,h₀,⟨_,⟨pw,p'⟩,rfl⟩,?_⟩
  ext x
  constructor
  · intro h'
    refine ⟨h'.1,?_⟩
    rw [pr] at h'
    obtain ⟨r,t,rfl⟩ := h'
    exact ⟨_,⟨t.1,cut_inside s₀.right k₀ s₁ _ t.2⟩,rfl⟩
  rintro ⟨h',r,t,rfl⟩
  obtain ⟨q,hq,eq₀⟩ := (v₀ _).mp h'
  obtain rfl := e.inj _ _ eq₀
  rw [pr]
  exact ⟨_,⟨t.1,hq.1⟩,rfl⟩

end IU13B1.Overlap
