import IU13BGapShort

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
theorem long_windows [Countable V.obj] {A' y : (s₀.world g).obj} :
    let M := s₀.world g
    let e := checkInclusion s₀.site (s₀.before g)
    let o := tail_order e (cut_order sys.iter.orderOn k₀) car
    let B := Cross.graph o
    Lifts M B.carrier B.edges A' → Reading.Master M B.carrier B.edges A' y →
      ∀ i, M.mem i (e.j d) → ¬M.mem i (e.j a) → Window o A' y i := by
  intro M e o B lift master i id na
  have := extension_countable s₀.site (s₀.before g)
  have h := M.laws.omegaTwo_spec.1.1.1 _ (prior_small sys s₀ g dd) _ id
  obtain ⟨x,xd,rfl⟩ := (e.members _ _).mp id
  have od := ord_mem V.laws.omegaTwo_spec.1.1 dd
  have l : V.sub a x :=
    (ord_compare (ord_mem od xd) (ord_mem od ai)).resolve_right (fun m => na ((e.mem _ _).mpr m))
  have z := at_cut s₀.it od k₀ (od.1 _ xd) (V.laws.omegaTwo_spec.1.1.1 _ dd _ xd)
  exact window o (quotient_projections s₀ g k₀ dd ai car) h
    (tail_projection e car z l) (lifts_raw o B lift) ((master_graph o B).mp master)

theorem strengthened (ordr : OrderOn V P L) (N : Presentation (internalOrder ordr))
    (m : Reading.Master V N.carrier N.edges A p) (u : Refines (internalOrder ordr) q p) :
    Reading.Master V N.carrier N.edges A q :=
  (master_graph ordr N).mpr (strengthen_master ordr ((master_graph ordr N).mp m) u.1 u.2.2)

end IU13B1.Gap
