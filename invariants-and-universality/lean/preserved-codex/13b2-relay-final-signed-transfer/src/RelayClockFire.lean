import RelayClockTable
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

theorem fire_test (M : Presentation O) (g : Generic O G)
    (h₁ : Checked V M.carrier A X₁) (h₂ : Checked V M.carrier U Y₁)
    (h₃ : Checked V M.carrier R X) (h₄ : Checked V M.carrier L Y)
    (h₅ : Checked V M.carrier a Z) (h₆ : Checked V M.carrier f B)
    (h₇ : Checked V M.carrier V.omega D) (h₈ : Checked V M.carrier V.empty S)
    (p₀ : Checked V M.carrier p x) (i τ : V.obj) :
    let e := checkInclusion M g
    let ρ := push X₁ (push Y₁ (push X (push Y (push Z (push B (push τ (push D (V.env S))))))))
    genuineTrigger (extension M g) (extension M g).omega (extension M g).empty (e.j A)
      (e.j U) (e.j R) (e.j L) (e.j a) (e.j f) (g.name τ) (e.j p) (g.name i) ↔
      ∃ y ∈ G, Interpret V M.edges (push i (push x ρ)) genuine_fo.choose y := by
  intro e ρ
  have check (x y) (k : Checked V M.carrier x y) : e.j x = g.name y := check_eq M g k
  rw [← e.natural,← e.zero,check _ _ h₁,check _ _ h₂,check _ _ h₃,check _ _ h₄,check _ _ h₅,
    check _ _ h₆,check _ _ h₇,check _ _ h₈,check _ _ p₀]
  exact (genuine_fo.choose_spec (extension M g) (g.name ∘ push i (push x ρ))).symm.trans
    (satisfaction M g _ _)

theorem pure_trigger (c : Collapse V H A U f forms)
    {d : Cross.Stage V P L T D₀ X Y b}
    {N' K' J' C' : V.obj} (o : Mounted d N' K' J' C')
    (g : Generic (internalOrder d.it.orderOn) G)
    (v : Visible (checkInclusion d.site (d.before g)) ((d.before g).name τ) (ownFilter V A f I))
    (p₀ : V.mem p A) (p₁ : V.mem p R) (W : Stock (d.world g)) :
    let e := checkInclusion d.site (d.before g)
    let j := (d.before g).name
    p ∈ raisedFilter V A R L a I (d.world g) (localValue e (j τ) f) (d.active g W) ↔
      ∃ w ∈ segment V G Y, ∃ i, V.atPair w b i ∧
        genuineTrigger (d.world g) (d.world g).omega (d.world g).empty
          (e.j A) (e.j U) (e.j R) (e.j L) (e.j a) (e.j f) (j τ) (e.j p) (j i) := by
  intro e j
  obtain ⟨M,x,y,_⟩ := o.evaluated g W
  refine (triggered c o g v p₀ p₁ W).trans ?_
  refine exists_congr fun w => and_congr_right fun _ => exists_congr fun i => and_congr_right fun _ => ?_
  rw [x,y]
  exact (genuine_iff M).symm

end IU13B2.Dyadic.InternalTree.Loom
