import RelayPadDisabled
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

structure matchedObserver (V : ZFCModel.{0}) (J Q R X : V.obj) (r t : GraphReader V) : Prop
    extends sameMachine V J r t where
  places : ∀ i, V.mem i V.omega → Has V t.listing i
  width : V.sub J X
  quiet : ∀ i a n, V.mem i V.omega → V.atPair r.listing i a → ¬V.mem a J → V.mem n V.omega →
    ¬enabledCell V Q R X t.observer t.listing i n

variable {r : GraphReader V} {σ : Fin 24 → V.obj}

theorem agreesOn.reduce (a : agreesOn V forms S U P L Q R r₀ (readWindow σ))
    (m : ∀ θ ∈ l, θ ∈ forms) : agreesOn V l S U P L Q R r₀ (readWindow σ) :=
  fun u y θ h => a u y θ (m θ h)

theorem agreesOn.extendedQuery (a : agreesOn V forms S U P L Q R (refArgs V r π z) (readWindow σ))
    (t : V.isTrans U) (p : V.mem Q U) (q : V.mem R U)
    (w : ∀ n, V.mem (readWindow σ n) U) (k : V.sub S U)
    {F : LocalFact} (j : codesIn (fun V _ r => F V r)) (l' : j.choose ∈ forms)
    (u : Fin 5 → V.obj) (v : ∀ n, V.mem (u n) S) :
    F V (entryLine u Q R (readWindow σ)) ↔ F V (entryLine u P L (refArgs V r π z)) := by
  have b := entryLine.valid (J := fun x => V.mem x U) (fun n => k _ (v n)) p q w
  exact ((j.choose_spec _ _ t _ b).symm.trans (a _ v _ l')).trans
    (finiteSlots.full j (probeSlots _ _ _ _ _ _))

theorem agreesOn.observer [Countable V.obj]
    {sys : System V P L T D₀ φ ψ} {c : Cut V P J Q}
    {M : Presentation (internalOrder (cut_order sys.iter.orderOn c))}
    (a : agreesOn V fullQueries S U Q L B R (refArgs V r π z) (readWindow σ))
    (u : exposedTape sys c M r) (d : hardware V J r) (v : readsGraph M r Q₀ R₀ p q τ)
    (j : V.mem J V.omegaTwo) (h : alphabet V J S) (m : ∀ x ∈ stored V r, V.mem x S)
    (t : V.isTrans U) (p₀ : V.mem B U) (q₀ : V.mem R U)
    (w : ∀ n, V.mem (readWindow σ n) U) (k : V.sub S U) :
    matchedObserver V J B R (readWindow σ 3) r (readerOf V (readWindow σ) 8) := by
  have am := a.reduce (l := machineQueries) (by intro θ i; simp [fullQueries,signalQueries,i])
  have o := h.transitive _ h.omega
  refine ⟨am.network h m t p₀ q₀ w k,?_,?_,?_⟩
  · intro i n
    obtain ⟨_,l,_⟩ := d.listing
    exact (a.extendedQuery t p₀ q₀ w k (ciHas 27 0) List.mem_cons_self (fun _ => i)
      (fun _ => o _ n)).mpr ⟨_,(l.2 _ n).2⟩
  · intro x i
    exact (a (fun _ => x) (fun _ => h.transitive _ h.length _ i) (.mem 0 10)
      (by simp [fullQueries,signalQueries])).mpr (V.laws.omegaTwo_spec.1.1.1 _ j _ i)
  intro i x n b e₀ y l
  exact fun b₀ => u.disabled d v e₀ l y
    ((a.extendedQuery t p₀ q₀ w k ciEnabled (by simp [fullQueries,signalQueries])
      _ (five_valid (J := fun x => V.mem x S) (o _ b) (o _ l) h.omega h.omega h.omega)).mp b₀)

end IU13B2.Dyadic.InternalTree.Loom
