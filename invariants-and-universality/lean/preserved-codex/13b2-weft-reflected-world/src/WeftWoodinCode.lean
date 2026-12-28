import WeftCofinalCode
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

def CodedWoodin (V : ZFCModel.{0}) (o δ : V.obj) :=
  (V.Card δ ∧ V.mem o δ ∧ V.Cofinality δ δ ∧ LimitSize V δ) ∧
    ∃ H X, CodeLevels V δ H ∧ V.atPair H δ X ∧
    ∀ A, V.sub A X → ∃ κ, V.mem κ δ ∧ V.Card κ ∧ V.mem o κ ∧
      ∀ l, V.mem κ l → V.mem l δ → CodeStrength V o δ A κ l

theorem woodin_form (o δ : Nat) : Uniform (fun M s => CodedWoodin M (s o) (s δ)) := by
  unfold CodedWoodin
  repeat first | apply strength_form | apply levels_form | apply cardinal_form | apply cofinal_form | apply limit_form | apply SyntaxAll.entryF | apply subF | apply memF | apply con | apply toF | apply exF | apply allF

theorem woodin_code : CodedWoodin V V.omega δ ↔ Woodin V δ := by
  unfold CodedWoodin Woodin Inaccessible
  rw [limit_size]
  refine and_congr_right fun d => exists_congr fun H => ?_
  have all (X) :
      (∀ A, V.sub A X → ∃ κ, V.mem κ δ ∧ V.Card κ ∧ V.mem V.omega κ ∧
        ∀ l, V.mem κ l → V.mem l δ → CodeStrength V V.omega δ A κ l) ↔
      (∀ A, V.sub A X → ∃ κ, V.mem κ δ ∧ V.Card κ ∧ V.mem V.omega κ ∧
        ∀ l, V.mem κ l → V.mem l δ → Strength V δ A κ l) := by
    refine forall_congr' fun A => imp_congr_right fun _ => exists_congr fun κ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun l => imp_congr_right fun _ => imp_congr_right fun h => strength_code h
  constructor
  · rintro ⟨X,a,h,t⟩
    have k := (levels_code d.1.1).mp a
    obtain ⟨_,w⟩ := k.1
    obtain rfl := map_at w h
    exact ⟨k,(all _).mp t⟩
  rintro ⟨k,h⟩
  obtain ⟨_,w⟩ := k.1
  exact ⟨_,(levels_code d.1.1).mpr k,(w.2 _ (end_mem V δ)).2,(all _).mpr h⟩

theorem has_woodin_form : Uniform (fun M s => ∃ δ, CodedWoodin M (s 0) δ) := by
  apply exF
  apply woodin_form

end IU13B2.Dyadic.InternalTree.Loom
