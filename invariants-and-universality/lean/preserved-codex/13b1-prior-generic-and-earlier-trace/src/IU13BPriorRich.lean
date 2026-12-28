import IU13BPriorCourses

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


def Rich (M : Presentation Ω) :=
  ∀ p, V.mem p M.carrier → ∀ H S f a, V.sub M.carrier H → V.sub S H →
    V.mem a S → Count V S → Fragment.Rule V H f →
      ∃ A q, Count V A ∧ V.sub S A ∧ V.sub A H ∧ Fragment.Closed V H f A ∧
        Refines Ω q p ∧ Reading.Master V M.carrier M.edges A q

theorem closed_master (w : Reading.Master V M.carrier M.edges A q) (s : V.sub M.carrier H)
    (c : Contains V S H A f) :
    ∃ B, Count V B ∧ V.sub S B ∧ V.sub B H ∧ Fragment.Closed V H f B ∧
      Reading.Master V M.carrier M.edges B q := by
  obtain ⟨B,k,m,i,r,b⟩ := c
  refine ⟨B,k,m,i,r,w.1,?_⟩
  intro D₀ d₀ dense' p₀ l v
  obtain ⟨x,xa,j,h⟩ := w.2 _ ((b _).mp d₀).1 dense' _ l v
  exact ⟨x,(b _).mpr ⟨xa,s _ (dense'.1 _ j)⟩,j,h⟩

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

include sys ai dd in
theorem rich [Countable V.obj] :
    Rich (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car)) := by
  let B := Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car)
  intro p mp H S f a sh ss ne cs rule
  obtain ⟨Z,N,c,k⟩ := courses s₀.site (s₀.before g) rule cs ss ne
  obtain ⟨X,j,r⟩ := meetings sys s₀ g k₀ dd ai car ((B.valid _).mp mp) Z
  obtain ⟨h,t,v⟩ := k X j
  obtain ⟨q,A,A₂,_,u,pair,cl,_,pq,small,names,m⟩ := r N h c t
  obtain ⟨A',k',s',i',l',w⟩ := closed_master (M := B) m sh (v _ _ u pair cl small names)
  exact ⟨A',q,k',s',i',l',(B.edge _ _).mp pq,w⟩

end IU13B1.Prior
