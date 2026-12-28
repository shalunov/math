import ShuttleBandInputs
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem descend_signed {r' v' H' : E.obj} (w : OnOld V Q₀ R₀ G e r' v' H')
    (total : ∀ x, V.mem x (C V) → ∃ y, V.mem y (C V) ∧ e.j y = E.app v' (e.j x))
    (a : Circuit V X Y Z F) (h : V.mem i X) (c : compiled V X Y K π i k) (b : V.Map k (C V) D)
    (u : Count V A) (j : Inclusion E W₀) (l : Inclusion V W₀)
    (d : ∀ x, j.j (e.j x) = l.j x) {t : W₀.obj} (z : onHull V A Q₀ R₀ B k G l t) :
    ∃ t', onHull V A Q₀ R₀ B k G e t' := by
  obtain ⟨U,o,y⟩ := small_inputs u
  have t₀ := (compiled_band a h c b o (fun _ m => ((y _).mp m).2)).up b e
  obtain ⟨B',r⟩ := old_marks w B
  have q : ∀ x, E.mem x (e.j U) → (E.mem x B' ↔
      testPoint W₀ (j.j (E.app (e.j k) x)) t) := by
    intro p m
    obtain ⟨x,m',rfl⟩ := (e.members _ _).mp m
    obtain ⟨g,f⟩ := (y _).mp m'
    obtain ⟨y',v,r'⟩ := total _ f
    have v₀ := (w.2.2.2.2 x y' f).mpr r'.symm
    rw [lift_app e b f,d]
    exact (r _ _ f v₀).trans (z.2 _ _ g f v v₀)
  obtain ⟨p,m,s⟩ := t₀.down (lift_map e b) j z.1 q
  refine ⟨p,m,?_⟩
  intro x y' g f _ v
  have eq := s _ ((e.mem _ _).mpr ((y _).mpr ⟨g,f⟩))
  rw [lift_app e b f] at eq
  exact (r _ _ f v).symm.trans eq

end IU13B2.Dyadic.InternalTree.Loom
