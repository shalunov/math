import IU13BGapBefore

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

include dd ai k₀ car in
theorem quotient_projections :
    Projections (s₀.world g) Y₀ ((checkInclusion s₀.site (s₀.before g)).j L) := by
  let e := checkInclusion s₀.site (s₀.before g)
  let K := s₀.world g
  let o := tail_order e (cut_order s₀.it.orderOn k₀) car
  have od := ord_mem V.laws.omegaTwo_spec.1.1 dd
  constructor
  intro i ib p q mp pr
  rcases ord_compare (ord_mem K.laws.omegaTwo_spec.1.1 ib) (ordinal_up e od) with l|l
  · obtain ⟨r,v,rfl⟩ := (car _).mp mp
    have pp := image_prefix e (earlier_prefix s₀.it ((k₀ _).mp v.1).1 ((k₀ _).mp v.1).2)
    have k : Bank13B2.Prefix K (e.j r) i (e.j r) := by
      intro x
      refine ⟨fun h => ?_,fun h => h.1⟩
      obtain ⟨m,a,b,eq,u⟩ := (pp _).mp h
      exact ⟨m,a,b,eq,l _ u⟩
    obtain rfl := eq_pre pr k
    exact ⟨mp,o.refl _ mp,fun _ _ _ h => h,fun z zm _ h => ⟨z,zm,h,o.refl _ zm⟩⟩
  obtain ⟨x,xd,rfl⟩ := (e.members _ _).mp l
  rcases ord_compare (ord_mem od xd) (ord_mem od ai) with xa|xa
  · have v := tail_projection e car
      (at_cut s₀.it od k₀ (od.1 _ xd) (V.laws.omegaTwo_spec.1.1.1 _ dd _ xd)) xa
    obtain ⟨m,u,t,r⟩ := v _ _ mp pr
    refine ⟨m,u,t,?_⟩
    intro z b h a
    obtain ⟨y,c,l,j⟩ := r _ b h a
    exact ⟨y,c,l,(v _ _ c j).2.1⟩
  obtain ⟨r,v,rfl⟩ := (car _).mp mp
  obtain ⟨u,h⟩ := prefix_exists V r x
  obtain rfl := eq_pre pr (image_prefix e h)
  obtain ⟨m,k,b,c⟩ := below_prior s₀ g k₀ dd ai v xa h
  refine ⟨(car _).mpr ⟨_,m,rfl⟩,(e.graph _ _ _).mpr k,?_,?_⟩
  · intro z j t w
    obtain ⟨s,r,rfl⟩ := (car _).mp j
    exact (e.graph _ _ _).mpr (b _ r ((early_iff e).mp t) ((e.graph _ _ _).mp w))
  intro z j t _
  obtain ⟨s,r,rfl⟩ := (car _).mp j
  obtain ⟨y,e',l,u⟩ := c _ r ((early_iff e).mp t)
  exact ⟨_,(car _).mpr ⟨_,e',rfl⟩,(e.graph _ _ _).mpr l,(e.graph _ _ _).mpr u⟩

end IU13B1.Gap
