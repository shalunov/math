import WeftStrengthCode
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

open IU13B1.Large
variable {δ α κ η ρ : V.obj}
open SyntaxAll

theorem cardinal_form (k : Nat) : Uniform (fun M s => M.Card (s k)) := by
  unfold Sets.Card
  repeat first | apply ord_form | apply equiF | apply memF | apply con | apply notF | apply toF | apply allF

theorem image_form (a b : Nat) : Uniform (fun M s => CofinalImage M (s a) (s b)) := by
  apply SyntaxAll.change (P₀ := fun M s => ∃ f, M.Map f (s a) (s b) ∧ ∀ x, M.mem x (s b) →
    ∃ i y, M.mem i (s a) ∧ M.atPair f i y ∧ (x = y ∨ M.mem x y))
  · repeat first | apply graph_mapF | apply SyntaxAll.entryF | apply memF | apply eqF | apply con | apply dis | apply toF | apply allF | apply exF
  intro M s
  refine exists_congr fun f => and_congr_right fun g => forall_congr' fun x =>
    imp_congr_right fun _ => exists_congr fun i => ?_
  constructor
  · rintro ⟨_,m,h,l⟩
    exact ⟨m,(map_at g h).symm ▸ l⟩
  rintro ⟨m,l⟩
  exact ⟨_,m,(g.2 _ m).2,l⟩

theorem cofinal_form (a b : Nat) : Uniform (fun M s => M.Cofinality (s a) (s b)) := by
  change Uniform (fun M s => M.Card (s a) ∧ CofinalImage M (s a) (s b) ∧
    ∀ x, M.mem x (s a) → ¬ CofinalImage M x (s b))
  repeat first | apply cardinal_form | apply image_form | apply memF | apply con | apply notF | apply toF | apply allF

def LimitSize (V : ZFCModel.{0}) (a : V.obj) :=
  ∀ x, V.mem x a → ∃ y, (∀ u, V.mem u y ↔ V.sub u x) ∧ IU13B1.Large.Small V a y

theorem limit_form (a : Nat) : Uniform (fun M s => LimitSize M (s a)) := by
  unfold LimitSize IU13B1.Large.Small
  repeat first | apply cardF | apply memF | apply subF | apply con | apply SyntaxAll.cond | apply toF | apply allF | apply exF

theorem limit_size :
    LimitSize V δ ↔ ∀ x, V.mem x δ → IU13B1.Large.Small V δ (V.power x) := by
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨y,l,d⟩
    obtain rfl : y = V.power x := V.laws.ext _ _ fun u => (l u).trans (V.laws.power_spec _ _).symm
    exact d
  exact fun h => ⟨V.power x,fun _ => V.laws.power_spec _ _,h⟩

end IU13B2.Dyadic.InternalTree.Loom
