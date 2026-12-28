import IU13BPriorDivergence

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


variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a)
    (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))
    (mt : Mounted s₀ X Y U H)
variable {X₀ : (s₀.world g).obj}

def Applied (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (X₀ : (s₀.world g).obj) :=
  let M := s₀.world g
  let e := checkInclusion s₀.site (s₀.before g)
  let I := filterObj s₀.site (s₀.before g)
  ∃ d, V.mem a d ∧ V.mem d V.omegaTwo ∧ V.Cofinality V.omegaOne d ∧
    ∃ J, ∃ k₀ : Cut V P d J, ∃ Y₀, ∃ car : Carrier e J a (segment V G Q) Y₀,
    let B := Cross.graph (tail_order e (cut_order s₀.it.orderOn k₀) car)
    ∃ f, GraphName B (e.j a) I (e.j R) f ∧
      ∀ h, Pairing M h → ∃ U p τ, Evaluator B h M.empty (M.succ M.one) M.empty U ∧
        p ∈ projected e (segment V G J) ∧ Reliable B h p τ ∧ Short.Trace B X₀ f U τ p ∧
        ∀ P' L' T' D' φ' ψ', ∀ sys' : System M P' L' T' D' φ' ψ',
          (AtOne sys' X₀ ∧ Scrutiny sys' X₀) ∨
          (¬AtOne sys' X₀ ∧ ∀ ls l Y, M.Map l M.omega Y →
            Divergence B sys' I (e.j a) (e.j d) p τ h X₀ f l ls)

include sys mt in
theorem applied [Countable V.obj] (s : Comparison s₀ g A₀ z₀ X₀) : Applied s₀ g X₀ := by
  obtain ⟨d,i,j,cf,J,k,Y,car,u,_,f,gr,_,all⟩ := s
  refine ⟨d,i,j,cf,J,k,Y,car,f,gr,?_⟩
  intro h pair
  obtain ⟨U,ev,p,τ,_,_,_,_,_,pg,rel,tra,_,_,_,_,_,_,test⟩ := all h pair
  refine ⟨U,p,τ,ev,pg,rel,tra,?_⟩
  intro P' L' T' D' φ' ψ' sys'
  rcases test P' L' T' D' φ' ψ' sys' with ok|⟨_,no,_⟩
  · exact .inl ok
  exact .inr ⟨no,fun ls l Y' ml =>
    divergence sys s₀ g A₀ k j i car mt (u.valid _ pg) sys' gr pair no τ U ev rel tra ls l Y' ml⟩

end IU13B1.Prior
