import RelayUniformChoice
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

theorem cone_signature (M : Presentation O)
    (A U R L a f τ T K B : V.obj) :
    ∃ θ : Formula, ∃ ρ : Nat → V.obj, ∀ {G}, ∀ g : Generic O G,
      ∀ i, let e := checkInclusion M g
           Formula.holds g.mem (g.name ∘ push i ρ) θ ↔
           coneTest (extension M g) (e.j A) (e.j U) (e.j R) (e.j L) (e.j a) (e.j f)
             (g.name τ) (g.name T) (g.name K) (e.j B) (g.name i) := by
  obtain ⟨A',a₁⟩ := labels_total V M.carrier A
  obtain ⟨U',u⟩ := labels_total V M.carrier U
  obtain ⟨R',r⟩ := labels_total V M.carrier R
  obtain ⟨L',l⟩ := labels_total V M.carrier L
  obtain ⟨a',m⟩ := labels_total V M.carrier a
  obtain ⟨f',n⟩ := labels_total V M.carrier f
  obtain ⟨B',b⟩ := labels_total V M.carrier B
  obtain ⟨θ,w⟩ := cone_fo 1 2 3 4 5 6 7 8 9 10 0
  let ρ := push A' (push U' (push R' (push L' (push a' (push f' (push τ (push T (push K (V.env B')))))))))
  refine ⟨θ,ρ,?_⟩
  intro G g i e
  have check (x y) (k : Checked V M.carrier x y) : e.j x = g.name y := check_eq M g k
  rw [check _ _ a₁,check _ _ u,check _ _ r,check _ _ l,check _ _ m,check _ _ n,check _ _ b]
  exact w (extension M g) (g.name ∘ push i ρ)

def recordsBefore (M : Presentation O) (U f Q L τ b x : V.obj) :=
  ∀ {G}, ∀ g : Generic O G, b ∈ G → ∃ I,
    LocalFilter V (V.app f Q) (V.app f L) U I ∧ Visible (checkInclusion M g) (g.name τ) I ∧
      V.app f x ∈ I

end IU13B2.Dyadic.InternalTree.Loom
