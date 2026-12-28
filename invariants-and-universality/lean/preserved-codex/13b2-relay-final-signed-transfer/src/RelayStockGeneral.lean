import RelayStockVote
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

theorem needsEveryCheck (V : ZFCModel.{0}) :
    Needs V (fun A => ∀ P X, V.mem P A → V.mem X A →
      ∃ a, V.mem a A ∧ Checked V P X a) := by
  apply (needsFour (V := V) (fun P X _ _ a => Checked V P X a) (dChecked V 1 2 0)).gives
  exact fun _ h P X p x => h _ _ _ _ p x p p (labels_total V P X)

theorem InnerHull.evaluations [Countable V.obj]
    (h : InnerHull V (ownDense :: requestNames V ((needList V [φ]).choose ++ l)) X A U f)
    (d : universalVotes V [φ] A)
    (ch : ∀ P X, V.mem P A → V.mem X A → ∃ a, V.mem a A ∧ Checked V P X a)
    (p : V.mem M.carrier A) (q : V.mem M.edges A) {s : Fin 24 → V.obj}
    (b : ∀ j, V.mem (s j) A)
    (v : ∀ {I}, ∀ g : Generic O I, evaluated M g φ (readWindow s)) :
    ∀ q, V.mem q (V.app f M.carrier) → everyReading V U (V.app f M.carrier) (V.app f M.edges)
      q V.omega (V.app f ∘ s) φ := by
  have bs : ∀ i, V.mem (readWindow s i) A := by
    intro i
    unfold readWindow
    split <;> apply b
  choose t m c using fun i => ch M.carrier (readWindow s i) p (bs i)
  intro _ _ Y B _ w _
  obtain ⟨Y',u⟩ := h.switch p q w.generic
  obtain ⟨⟨N,n,k⟩,a,j,z⟩ := d.2 _ p
  have eq := entireRange.unique w.values (u.pair n k).values
  subst Y'
  rw [window_map]
  apply (u.sampled_iff (r₀ := readWindow s) (s := t) (List.mem_singleton_self φ)
    k n z j c bs m).mpr
  apply u.elect.from_generic (in_push _ (in_push t m j) n) (d.1 _ (List.mem_singleton_self φ))
  intro I g
  apply (satisfaction M g φ _).mpr
  exact (evaluated_iff M g φ c k z).mp (v g)

end IU13B2.Dyadic.InternalTree.Loom
