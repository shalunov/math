import RelayBindSpan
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}


def stuck (V : ZFCModel.{0}) (Ω P L U B R Z S j : V.obj) :=
  ∃ i, V.mem i j ∧ ¬movesUntil V Ω P L U B R Z S i j

theorem Serviced.all [Countable V.obj] (h : Serviced V U J B R) (n : Count V U)
    (it : Iteration V P L T D₀) (j₀ : V.mem J V.omegaTwo)
    (e : eachStep V P L U B R Z S J) : travels V V.omega P L U B R Z S J := by
  obtain ⟨D,d⟩ := V.cut J (push V.omega (push P (push L (push U (push B (push R
    (push Z (V.env S))))))))
    (fun t => stuck V (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 8) (t 0))
    (by unfold stuck; repeat first | apply dMoves | apply D.neg | apply D.some | apply D.both | apply D.atom)
  change ∀ j, V.mem j D ↔ V.mem j J ∧ stuck V V.omega P L U B R Z S j at d
  intro i j i₀ j₁ l
  have o := ord_mem V.laws.omegaTwo_spec.1.1 j₀
  rcases o.2.2 _ _ i₀ j₁ with rfl|v|v
  · exact moves_refl it
  · by_contra no
    obtain ⟨x,y,min⟩ := V.laws.foundation _ (nonempty_set ((d j).mpr ⟨j₁,i,v,no⟩))
    obtain ⟨m,t,u,b⟩ := (d _).mp y
    have c := V.laws.omegaTwo_spec.1.1.1 _ j₀ _ m
    apply b
    apply h.toCut n it j₀ e (.inl m) _ (V.laws.omegaTwo_spec.1.1.1 _ c _ u) (o.2.1 _ m _ u)
    intro p q a z w
    rcases (ord_mem o m).2.2 _ _ a z with rfl|k|k
    · exact moves_refl it
    · exact Classical.byContradiction fun bad => min _ z ((d _).mpr ⟨o.1 _ m _ z,p,k,bad⟩)
    exact (not_self (w _ k)).elim
  exact (not_self (l _ v)).elim

theorem Serviced.through_all [Countable V.obj] (h : Serviced V U J B R) (n : Count V U)
    (it : Iteration V P L T D₀) (j₀ : V.mem J V.omegaTwo)
    (e : eachStep V P L U B R Z S J) (m : V.mem V.empty J) :
    movesUntil V V.omega P L U B R Z S V.empty J :=
  h.toCut n it j₀ e (.inr rfl) (h.all n it j₀ e)
    (V.laws.omegaTwo_spec.1.1.1 _ j₀ _ m) ((ord_mem V.laws.omegaTwo_spec.1.1 j₀).1 _ m)

end IU13B2.Dyadic.InternalTree.Loom
