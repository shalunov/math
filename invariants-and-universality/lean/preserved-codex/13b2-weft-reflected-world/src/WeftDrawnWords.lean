import WeftDrawnFinite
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
variable {P₀ Q₁ : V.obj → Prop} {Φ : V.obj → V.obj → Prop}

theorem drawn_bit (a : Panel V N S) (i : V.mem n V.omega) :
    drawn V S (fun x => V.mem n x) := by
  have eq (x) : V.mem x (V.singleton n) ↔ x = n :=
    (V.laws.pair_spec _ _ _).trans (iff_of_eq (or_self _))
  have b : V.mem (V.singleton n) (C V) :=
    (V.laws.power_spec _ _).mpr fun _ m => ((eq _).mp m).symm ▸ i
  refine drawn_congr (drawn_neg a (drawn_no_bits a b)) fun _ _ => not_not.trans ?_
  exact ⟨fun ⟨_,v,w⟩ => (eq _).mp w ▸ v,fun v => ⟨_,v,(eq _).mpr rfl⟩⟩

theorem drawn_word (a : Panel V N S) (m : V.mem k V.omega) (u : V.obj) :
    drawn V S (fun x => MatchesWord V x u k) := by
  obtain ⟨R,w⟩ := V.relate k (C V) (V.env u)
    (fun s => V.mem (s 0) (s 1) ↔ V.mem (s 0) (s 2)) (by int16410)
  change V.Rel k (C V) R (fun i x => V.mem i x ↔ V.mem i u) at w
  apply drawn_all a (sub_bound (V.omega_ord.1 _ m)) w
  intro i b
  have p := drawn_bit a (V.omega_ord.1 _ m _ b)
  by_cases t : V.mem i u
  · exact drawn_congr p fun _ _ => (iff_of_eq (iff_true _)).symm.trans (iff_congr Iff.rfl (iff_true_intro t).symm)
  exact drawn_congr (drawn_neg a p) fun _ _ =>
    (iff_of_eq (iff_false _)).symm.trans (iff_congr Iff.rfl (iff_false_intro t).symm)

end IU13B2.Dyadic.InternalTree.Loom
