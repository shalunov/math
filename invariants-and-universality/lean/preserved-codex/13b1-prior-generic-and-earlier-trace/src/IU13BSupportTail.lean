import IU13BSupportEntries

namespace IU13B1.Supports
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


variable (sys : System V P L T D φ ψ) (s₀ : Cross.Stage V P L T D Q R a)
    (g : Generic (internalOrder s₀.it.orderOn) G)
    (k₀ : Cut V P d J) (i₀ : V.mem a d) (d' : V.mem d V.omegaTwo)
    {Y₀ : (s₀.world g).obj} (v' : Carrier (checkInclusion s₀.site (s₀.before g))
      J a (segment V G Q) Y₀)
    {Z' : Set (s₀.world g).obj}
    (h' : Generic (internalOrder (tail_order (checkInclusion s₀.site (s₀.before g))
      (cut_order s₀.it.orderOn k₀) v')) Z')

include sys h' d' i₀ in
theorem tail_entries [Countable V.obj] {p : (s₀.world g).obj} (m : (s₀.world g).mem p Y₀) :
    p ∈ Z' ↔ ∀ x, (s₀.world g).mem x p → Occurs (s₀.world g) Z' x := by
  refine ⟨fun n _ t => ⟨_,n,t⟩,fun t => ?_⟩
  let e := checkInclusion s₀.site (s₀.before g)
  have o := ord_mem V.laws.omegaTwo_spec.1.1 d'
  have c : Cut V J a Q := fun _ => ⟨fun j =>
    ⟨cut_inside s₀.left k₀ (o.1 _ i₀) _ j,((s₀.left _).mp j).2⟩,fun j =>
      (s₀.left _).mpr ⟨((k₀ _).mp j.1).1,j.2⟩⟩
  obtain ⟨I,h,_,eq⟩ := Tail.reverse (cut_order s₀.it.orderOn k₀)
    (cut_projection s₀.it o k₀) s₀.here c (s₀.before g) e v' h'
  obtain ⟨W,w,rfl⟩ := enlarge_filter s₀.it d' k₀ h
  obtain ⟨r,hr,rfl⟩ := (v' _).mp m
  rw [eq,projected_iff]
  refine ⟨(entries sys w ((k₀ _).mp hr.1).1).mpr ?_,hr.1⟩
  intro x hx
  obtain ⟨z,hz,u⟩ := t _ ((e.mem _ _).mpr hx)
  rw [eq] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  exact ⟨_,hy.1,(e.mem _ _).mp u⟩

end IU13B1.Supports
