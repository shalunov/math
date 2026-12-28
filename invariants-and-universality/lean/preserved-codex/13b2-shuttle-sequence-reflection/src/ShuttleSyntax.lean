import ShuttleInitial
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

theorem inside_ex (V : ZFCModel.{0}) (H : V.obj) (r : Nat → V.obj) (φ : Formula) :
    Sat V H r (ex φ) ↔ ∃ x, V.mem x H ∧ Sat V H (push x r) φ := by
  change (¬ ∀ x, V.mem x H → ¬ Sat V H (push x r) φ) ↔ _
  simp only [not_forall,not_not,exists_prop]

theorem inside_both (V : ZFCModel.{0}) (H : V.obj) (r : Nat → V.obj) (φ ψ : Formula) :
    Sat V H r (both φ ψ) ↔ Sat V H r φ ∧ Sat V H r ψ := by
  change (¬ (Sat V H r φ → ¬Sat V H r ψ)) ↔ _
  exact Classical.not_imp.trans (and_congr_right fun _ => not_not)

theorem inside_either (V : ZFCModel.{0}) (H : V.obj) (r : Nat → V.obj) (φ ψ : Formula) :
    Sat V H r (either φ ψ) ↔ Sat V H r φ ∨ Sat V H r ψ := by
  change (¬Sat V H r φ → Sat V H r ψ) ↔ _
  exact imp_iff_not_or.trans (or_congr not_not Iff.rfl)

theorem inside_iff (V : ZFCModel.{0}) (H : V.obj) (r : Nat → V.obj) (φ ψ : Formula) :
    Sat V H r (iffF φ ψ) ↔ (Sat V H r φ ↔ Sat V H r ψ) := by
  exact (inside_both _ _ _ _ _).trans ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem inside_pair (h : V.isTrans H) (r : Nat → V.obj) (i j k : Nat)
    (u : V.mem (r i) H) (v : V.mem (r j) H) (w : V.mem (r k) H) :
    Sat V H r (IU11121.Forcing.Syntax.pair i j k) ↔ r k = V.pair (r i) (r j) := by
  have step (x) : Sat V H (push x r)
      (iffF (.mem 0 (k+1)) (either (.eq 0 (i+1)) (.eq 0 (j+1)))) ↔
      (V.mem x (r k) ↔ V.mem x (V.pair (r i) (r j))) := by
    rw [inside_iff,inside_either,V.laws.pair_spec]
    rfl
  constructor
  · intro t
    apply V.laws.ext
    intro x
    refine ⟨fun b => ((step x).mp (t x (h _ w _ b))).mp b,fun b => ((step x).mp (t x ?_)).mpr b⟩
    exact ((V.laws.pair_spec _ _ _).mp b).elim (fun a => a.symm ▸ u) (fun a => a.symm ▸ v)
  exact fun t x _ => (step x).mpr (by rw [t])

end IU13B2.Dyadic.InternalTree.Loom
