import IU13BGapEntryOrder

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

include sys dd ai k₀ car in
theorem long_entries [Countable V.obj] :
    ByEntries (tail_order _ (cut_order s₀.it.orderOn k₀) car) := by
  let e := checkInclusion s₀.site (s₀.before g)
  constructor
  · intro p q mp mq all
    obtain ⟨p,vp,rfl⟩ := (car _).mp mp
    obtain ⟨q,vq,rfl⟩ := (car _).mp mq
    apply (e.graph _ _ _).mpr
    apply assemble sys.iter ((k₀ _).mp vp.1).1 ((k₀ _).mp vq.1).1
    intro x w r
    obtain ⟨t,tm,u,h⟩ := all _ _ ((e.graph _ _ _).mpr r)
    obtain ⟨b,bv,rfl⟩ := (car _).mp tm
    exact ⟨b,((k₀ _).mp bv.1).1,(e.graph _ _ _).mp u,(e.graph _ _ _).mp h⟩
  intro Z z p m all
  obtain ⟨Z',gen,_,eq,_⟩ := exchange s₀ g k₀ dd ai car z
  obtain ⟨p,vp,rfl⟩ := (car _).mp m
  rw [eq]
  apply (projected_iff e _).mpr
  refine ⟨(support_test sys gen ((k₀ _).mp vp.1).1).mpr ?_,vp.1⟩
  rintro x ⟨w,r⟩ y pr
  have k := image_prefix e pr
  rw [e.succ] at k
  have j := all _ ⟨_,(e.graph _ _ _).mpr r⟩ _ k
  rw [eq] at j
  exact ((projected_iff e _).mp j).1

end IU13B1.Gap
