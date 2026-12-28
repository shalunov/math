import RelayReachFinite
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

theorem Recordable.depends {W : (Nat → V.obj) → Prop} (r : Recordable V W) :
    ∃ n : Nat, ∀ s t : Nat → V.obj, (∀ i, i < n → s i = t i) → (W s ↔ W t) := by
  obtain ⟨φ,p⟩ := r
  obtain ⟨n,q⟩ := record_support V φ
  refine ⟨n,?_⟩
  intro s t a
  rw [←p,←p]
  apply q
  intro i u
  rcases i with _|(_|(_|(_|(_|i))))
  all_goals first | rfl | exact a i (by omega)

theorem risingRows.reflect {W : (Nat → V.obj) → Prop} (h : risingRows V F)
    (r : Recordable V W) :
    closedOften V (fun a => earlierRows V F a →
      ∀ s : Nat → V.obj, (∀ i, V.mem (s i) (V.app F a)) →
        (∃ x, V.mem x (C V) ∧ W (push x s)) → ∃ x, V.mem x (V.app F a) ∧ W (push x s)) := by
  obtain ⟨n,q⟩ := r.depends
  obtain ⟨f,m,v⟩ := h.reachMap r n (V.env V.empty)
  refine ⟨f,m,?_⟩
  intro a i c b s p u
  let k := fun j : Fin n => s j.val
  have eq (x) : W (push x s) ↔ W (push x (tack (V.env V.empty) k)) := by
    apply q
    intro j t
    cases j with
    | zero => rfl
    | succ j =>
      change s j = tack (V.env V.empty) k j
      rw [tack,dite_eq_left (by omega)]
  obtain ⟨l,d,w⟩ := b.tuple i h k (fun _ => p _)
  have o := V.laws.omegaTwo_spec.1.1.1 _ i _ d
  obtain ⟨x,e,k'⟩ := u
  obtain ⟨y,z,p'⟩ := v _ o k (fun j => (h.row o).mpr (w j)) ⟨x,e,(eq _).mp k'⟩
  exact ⟨_,h.mono _ _ i (c _ _ d (m.2 _ o).2) _ ((h.row (m.2 _ o).1).mp z),(eq _).mpr p'⟩

end IU13B2.Dyadic.InternalTree.Loom
