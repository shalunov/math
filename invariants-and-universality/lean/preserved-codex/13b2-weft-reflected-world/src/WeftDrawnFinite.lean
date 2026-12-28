import WeftDrawnSome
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

theorem drawn_and (a : Panel V N S) (p : drawn V S P₀) (q : drawn V S Q₁) :
    drawn V S (fun x => P₀ x ∧ Q₁ x) := by
  obtain ⟨A,h,c⟩ := drawn_neg a p
  obtain ⟨B,l,d⟩ := drawn_neg a q
  obtain ⟨Y,w,u⟩ := count_union (single_count V A) (single_count V B)
  have eq (x) : V.mem x Y ↔ x = A ∨ x = B :=
    (u _).trans (or_congr ((V.laws.pair_spec _ _ _).trans (iff_of_eq (or_self _)))
      ((V.laws.pair_spec _ _ _).trans (iff_of_eq (or_self _))))
  have sub : V.sub Y S := fun _ b => ((eq _).mp b).elim
    (fun e => e.symm ▸ h) (fun e => e.symm ▸ l)
  refine drawn_congr (drawn_none a sub w) fun x i => ?_
  constructor
  · intro m
    exact ⟨by_contra fun v => m ⟨_,(eq _).mpr (.inl rfl),(c _ i).mpr v⟩,
      by_contra fun v => m ⟨_,(eq _).mpr (.inr rfl),(d _ i).mpr v⟩⟩
  rintro ⟨p₁,q₁⟩ ⟨D,e,b⟩
  rcases (eq _).mp e with rfl|rfl
  · exact (c _ i).mp b p₁
  exact (d _ i).mp b q₁

theorem drawn_true (a : Panel V N S) : drawn V S (fun _ => True) := by
  have b : V.mem V.empty (C V) :=
    (V.laws.power_spec _ _).mpr fun _ m => (V.laws.empty_spec _ m).elim
  exact drawn_congr (drawn_no_bits a b) fun _ _ =>
    iff_true_intro fun ⟨_,_,v⟩ => V.laws.empty_spec _ v

theorem drawn_const (a : Panel V N S) (β : Prop) : drawn V S (fun _ => β) := by
  by_cases b : β
  · exact drawn_congr (drawn_true a) fun _ _ => (iff_true_intro b).symm
  exact drawn_congr (drawn_neg a (drawn_true a)) fun _ _ =>
    ⟨fun q => (q trivial).elim,fun q _ => b q⟩

end IU13B2.Dyadic.InternalTree.Loom
