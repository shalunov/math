import WeftNor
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

structure Panel (V : ZFCModel.{0}) (N S : V.obj) : Prop where
  bank : nodeBank V N
  pool : classes V N S

variable {P₀ Q₁ : V.obj → Prop}

theorem drawn_none (a : Panel V N S) (h : V.sub Y S) (c : Count V Y) :
    drawn V S (fun x => ¬ ∃ D, V.mem D Y ∧ V.mem x D) := by
  have z : V.mem V.empty (C V) :=
    (V.laws.power_spec _ _).mpr fun _ m => (V.laws.empty_spec _ m).elim
  exact drawn_congr (drawn_nor a.bank a.pool h c z) fun _ _ =>
    and_iff_right (fun ⟨_,_,n⟩ => V.laws.empty_spec _ n)

theorem drawn_no_bits (a : Panel V N S) (r : V.mem u (C V)) :
    drawn V S (fun x => ¬ fires V u x) := by
  have z : V.sub V.empty S := fun _ m => (V.laws.empty_spec _ m).elim
  have sm : Count V V.empty := sub_bound ((V.laws.power_spec _ _).mp
    (show V.mem V.empty (C V) from
      (V.laws.power_spec _ _).mpr fun _ m => (V.laws.empty_spec _ m).elim))
  exact drawn_congr (drawn_nor a.bank a.pool z sm r) fun _ _ =>
    and_iff_left (fun ⟨_,n,_⟩ => V.laws.empty_spec _ n)

theorem drawn_neg (a : Panel V N S) (p : drawn V S P₀) : drawn V S (fun x => ¬P₀ x) := by
  obtain ⟨B,b,c⟩ := p
  have eq (x) : V.mem x (V.singleton B) ↔ x = B :=
    (V.laws.pair_spec _ _ _).trans (iff_of_eq (or_self _))
  have sub : V.sub (V.singleton B) S := fun _ h => ((eq _).mp h).symm ▸ b
  refine drawn_congr (drawn_none a sub (single_count V B)) fun x i => not_congr ?_
  apply Iff.trans _ (c x i)
  exact ⟨fun ⟨_,u,v⟩ => (eq _).mp u ▸ v,fun v => ⟨_,(eq _).mpr rfl,v⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
