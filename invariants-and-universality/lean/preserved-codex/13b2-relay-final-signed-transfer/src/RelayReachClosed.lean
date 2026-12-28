import RelayReachBounds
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

def closedOften (V : ZFCModel.{0}) (P : V.obj → Prop) :=
  ∃ b, V.Map b V.omegaTwo V.omegaTwo ∧
    ∀ a, V.mem a V.omegaTwo → closedUnder V b a → P a

theorem closedOften.constant {P : V.obj → Prop} (k : ∀ a, V.mem a V.omegaTwo → P a) :
    closedOften V P := by
  obtain ⟨_,r⟩ := V.relate V.omegaTwo V.omegaTwo (V.env V.omega)
    (fun s => s 0 = s 1) (by int16410)
  obtain ⟨b,m,_⟩ := select r (fun i t => ⟨i,t,rfl⟩)
  exact ⟨b,m,fun i t _ => k i t⟩

theorem closedOften.weaken {P Q : V.obj → Prop} (h : closedOften V P)
    (v : ∀ i, V.mem i V.omegaTwo → P i → Q i) : closedOften V Q := by
  obtain ⟨b,n,t⟩ := h
  exact ⟨b,n,fun _ u z => v _ u (t _ u z)⟩

theorem closedOften.combine {P Q : V.obj → Prop} (h : closedOften V P)
    (v : closedOften V Q) : closedOften V (fun a => P a ∧ Q a) := by
  obtain ⟨b,n,t⟩ := h
  obtain ⟨c,m,z⟩ := v
  obtain ⟨_,r⟩ := V.relate V.omegaTwo V.omegaTwo (push b (V.env c))
    (fun s => ∀ y, V.atPair (s 2) (s 0) y ∨ V.atPair (s 3) (s 0) y →
      y = s 1 ∨ V.mem y (s 1)) (by int16410)
  obtain ⟨f,w,k⟩ := select r (by
    intro i p
    have e := n.2 _ p
    have d := m.2 _ p
    rcases V.laws.omegaTwo_spec.1.1.2.2 _ _ e.1 d.1 with j|j|j
    · exact ⟨_,d.1,fun _ u => Or.inl (u.elim (fun x => (map_at n x).symm.trans j)
        (fun x => (map_at m x).symm))⟩
    · refine ⟨_,d.1,fun y u => ?_⟩
      rcases u with h'|h'
      · exact .inr ((map_at n h') ▸ j)
      exact .inl (map_at m h').symm
    refine ⟨_,e.1,fun y u => ?_⟩
    rcases u with h'|h'
    · exact .inl (map_at n h').symm
    exact .inr ((map_at m h') ▸ j))
  refine ⟨f,w,?_⟩
  intro a i o
  have sub := (ord_mem V.laws.omegaTwo_spec.1.1 i).1
  have up (u y) (l : V.mem u a) (p : V.atPair b u y ∨ V.atPair c u y) : V.mem y a := by
    have r := V.laws.omegaTwo_spec.1.1.1 _ i _ l
    have s := o _ _ l (w.2 _ r).2
    exact (k _ r _ p).elim (fun e => e.symm ▸ s) (sub _ s _)
  exact ⟨t a i (fun _ _ l p => up _ _ l (.inl p)),z a i (fun _ _ l p => up _ _ l (.inr p))⟩

end IU13B2.Dyadic.InternalTree.Loom
