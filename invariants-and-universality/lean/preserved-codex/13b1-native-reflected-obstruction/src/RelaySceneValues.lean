import RelayRangeWorld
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

def valuesAt (V : ZFCModel.{0}) (F : Nat → V.obj) (t : V.obj) : Nat → V.obj :=
  fun i => V.app (F i) t

theorem atReal_constant (V : ZFCModel.{0}) {x : V.obj} (b : V.mem x (C V)) :
    ∃ f, BorelMap V f ∧ ∀ t, V.mem t (C V) → V.app f t = x := by
  obtain ⟨_,r⟩ := V.relate (C V) (C V) (V.env x) (fun s => s 1 = s 2) (by int16410)
  obtain ⟨f,u,k⟩ := select r (fun _ _ => ⟨x,b,rfl⟩)
  refine ⟨_,⟨u,?_⟩,k⟩
  intro A _
  exact (constant_event V (V.mem x A)).agree (fun t j => by rw [show V.app f t = x from k _ j])

theorem atReal_identity (V : ZFCModel.{0}) :
    ∃ f, BorelMap V f ∧ ∀ t, V.mem t (C V) → V.app f t = t := by
  obtain ⟨_,r⟩ := V.relate (C V) (C V) (V.env V.omega) (fun s => s 0 = s 1) (by int16410)
  obtain ⟨f,u,k⟩ := select r (fun t i => ⟨t,i,rfl⟩)
  refine ⟨_,borel_map ⟨u,?_⟩,fun _ h => (k _ h).symm⟩
  intro i _
  exact (bit_event V i).agree (fun t j => by rw [show V.app f t = t from (k _ j).symm])

theorem Recordable.atValues {W : (Nat → V.obj) → Prop} (h : Recordable V W)
    (n : Nat) :
    Recordable V (fun s => ∃ v : Fin n → V.obj,
      (∀ j, V.atPair (s (j.val+2)) (s 1) (v j)) ∧
        W (push (s 0) (tack (fun _ => s 1) v))) := by
  apply Recordable.tuple
  intro ρ κ
  apply Recordable.both
  · apply record_fin
    exact fun j => Recordable.atPair V _ _ _
  exact h.pushed (fun _ => ρ 1) κ (ρ 0)

theorem Recordable.rows {W : (Nat → V.obj) → Prop} (h : Recordable V W)
    {F : Nat → V.obj} (m : ∀ i, ∃ D, V.Map (F i) (C V) D) :
    ∃ R, V.Rel V.omega (C V) R (fun i t => W (push i (valuesAt V F t))) := by
  obtain ⟨n,p⟩ := h.depends
  obtain ⟨R,u,v⟩ := (h.atValues n).relate V.omega (C V) F
  refine ⟨R,u,?_⟩
  intro i t k b
  apply (v _ _ k b).trans
  have eq (a : Fin n → V.obj) (z : ∀ j, V.atPair (F j.val) t (a j)) :
      W (push i (tack (fun _ => t) a)) ↔ W (push i (valuesAt V F t)) := by
    apply p
    intro j w
    cases j with
    | zero => rfl
    | succ j =>
      change tack (fun _ => t) a j = V.app (F j) t
      rw [tack,dite_eq_left (by omega)]
      exact (map_at (m j).choose_spec (z _)).symm
  constructor
  · rintro ⟨a,z,y⟩
    exact (eq a z).mp y
  intro z
  have entry (j : Fin n) := ((m j.val).choose_spec.2 _ b).2
  exact ⟨_,entry,(eq _ entry).mpr z⟩

end IU13B2.Dyadic.InternalTree.Loom
