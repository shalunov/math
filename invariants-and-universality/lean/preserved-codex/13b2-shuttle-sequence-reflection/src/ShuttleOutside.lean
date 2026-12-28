import ShuttleParameters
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

theorem small_ordinal_fixed (c : Collapse V H A U f forms) (k : V.mem x A)
    (m : V.mem x V.omegaOne) : V.app f x = x := by
  obtain ⟨B,i⟩ := V.cut V.omegaOne (push A (V.env f))
    (fun s => V.mem (s 0) (s 1) ∧ ¬ V.atPair (s 2) (s 0) (s 0)) (by int16410)
  change ∀ u, V.mem u B ↔ V.mem u V.omegaOne ∧ V.mem u A ∧ ¬ V.atPair f u u at i
  by_contra d
  have e : V.mem x B := (i _).mpr ⟨m,k,fun a => d (map_at c.maps.1 a)⟩
  obtain ⟨y,l,r⟩ := V.laws.foundation B (fun h => V.laws.empty_spec x (h ▸ e))
  obtain ⟨z,q,p⟩ := (i _).mp l
  have u := c.fixed q (below_one z) (by
    intro v t j
    by_contra a
    exact r v t ((i v).mpr ⟨V.laws.omegaOne_spec.1.1.1 _ z _ t,j,
      fun b => a (map_at c.maps.1 b)⟩))
  exact p (by simpa only [u] using (c.maps.1.2 _ q).2)

theorem height_out (c : Collapse V H A U f forms) (k : V.mem V.omegaTwo A) :
    ¬ V.mem (V.app f V.omegaTwo) A := by
  intro h
  have l := (own_height c k).1
  have u := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ l
  have z := (c.reflects h k).mpr u
  rw [small_ordinal_fixed c h l] at z
  exact not_self z

theorem cut_out [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (c : Collapse V H A U f forms) (k : V.mem V.omegaTwo A)
    (cut : Cut V P (V.app f V.omegaTwo) Q) (m : V.mem P A) :
    ¬ V.sub Q (V.app f P) := by
  have w := cut_width sys cut (own_ordinal c k V.laws.omegaTwo_spec.1.1)
    (own_height c k).2.1
  exact fun j => uncountable_reals V (ZFCModel.trans w (ZFCModel.trans (sub_bound j) (own_small c m)))

end IU13B2.Dyadic.InternalTree.Loom
