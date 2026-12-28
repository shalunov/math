import RelayAll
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

theorem slice_truth (M : Presentation O) (g : LocalFilter V M.carrier M.edges A G)
    (s : V.sub A H) (u : Tuples V A) {val : V.obj → E.obj} {X : E.obj}
    (v : NameSemantics M A G E val X) (d : localQueries V H M.carrier M.edges φ A)
    (b : Binds V (width φ) t r₀) (m : V.mem t A) (r : ∀ i, V.mem (r₀ i) A) :
    appeared M H G t φ ↔ Sat E X (val ∘ r₀) φ := by
  induction φ generalizing t r₀ with
  | eq i j =>
    exact (appearances_atoms M G (i := i) (j := j) b).1.trans (v.same _ _ (r i) (r j))
  | mem i j =>
    exact (appearances_atoms M G (i := i) (j := j) b).2.trans (v.member _ _ (r i) (r j))
  | bot => exact ⟨fun ⟨_,_,z⟩ => z,False.elim⟩
  | imp a b' ih jh =>
    obtain ⟨z,w,i,j⟩ := d
    exact (appears_imp M g z w m).trans (imp_congr
      (ih i (fun _ k => b _ (lt_of_lt_of_le k (le_max_left _ _))) m r)
      (jh j (fun _ k => b _ (lt_of_lt_of_le k (le_max_right _ _))) m r))
  | all a ih =>
    obtain ⟨z,w,i,j⟩ := d
    have f (x) (k : V.mem x A) :
        appeared M H G (V.ordered x t) a ↔ Sat E X (push (val x) (val ∘ r₀)) a := by
      have p : val ∘ push x r₀ = push (val x) (val ∘ r₀) := by
        funext n
        cases n <;> rfl
      rw [← p]
      apply ih j (pushed b x) (u _ _ k m)
      rintro (_|l)
      · exact k
      exact r l
    rw [appears_all M g u z w i m s,Sat]
    constructor
    · intro h y j
      obtain ⟨x,k,rfl⟩ := (v.domain y).mp j
      exact (f x k).mp (h x k)
    exact fun h x k => (f x k).mpr (h _ ((v.domain _).mpr ⟨_,k,rfl⟩))

end IU13B2.Dyadic.InternalTree.Loom
