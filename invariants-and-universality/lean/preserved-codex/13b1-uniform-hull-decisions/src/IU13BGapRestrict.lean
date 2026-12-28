import IU13BGapSections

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

include s₀ k₀ in
theorem old_restrict (v : Viable V J a (segment V G Q) p) (l : V.sub a i)
    (t : V.sub i d) (oi : V.Ordinal i) (h : Bank13B2.Prefix V p i r) :
    Viable V J a (segment V G Q) r := by
  obtain ⟨m,x,y,u⟩ := v
  exact ⟨(k₀ _).mpr ⟨prefix_condition s₀.it ((k₀ _).mp m).1 oi h,
    early_mono t (prefix_early h)⟩,x,y,(Bank13B2.shorten h l).mpr u⟩

include dd car k₀ in
theorem tail_restrict {p' i' x' : (s₀.world g).obj}
    (hp : (s₀.world g).mem p' Y₀)
    (hi : (s₀.world g).mem i' ((checkInclusion s₀.site (s₀.before g)).j d))
    (ha : ¬(s₀.world g).mem i' ((checkInclusion s₀.site (s₀.before g)).j a))
    (pr : Bank13B2.Prefix (s₀.world g) p' i' x') :
    (s₀.world g).mem x' Y₀ := by
  let e := checkInclusion s₀.site (s₀.before g)
  obtain ⟨i,bi,rfl⟩ := (e.members _ _).mp hi
  obtain ⟨p,vp,rfl⟩ := (car _).mp hp
  obtain ⟨r,hr⟩ := prefix_exists V p i
  obtain rfl := eq_pre pr (image_prefix e hr)
  have o := ord_mem V.laws.omegaTwo_spec.1.1 dd
  have li : V.sub a i := by
    rcases ord_compare (ord_mem o bi) (ord_mem V.laws.omegaTwo_spec.1.1 s₀.here) with u|u
    · exact u
    exact (ha ((e.mem _ _).mpr u)).elim
  exact (car _).mpr ⟨r,old_restrict s₀ k₀ vp li (o.1 _ bi) (ord_mem o bi) hr,rfl⟩

end IU13B1.Gap
