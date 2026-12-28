import RiseAtTrace
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

variable {K' E' : ZFCModel.{0}} {ι' : Inclusion V K'} {ν' : Inclusion V E'} {j' : Inclusion K' E'}

variable {A' : Stock V} {B' : V.Map f (C V) (C V)}


def Event (V : ZFCModel.{0}) (p : V.obj → Prop) :=
  ∃ B, BorelC V B ∧ ∀ x, V.mem x (C V) → (V.mem x B ↔ p x)

variable {P₀ Q₀ : V.obj → Prop}

theorem Event.agree (a : Event V P₀) (h : ∀ x, V.mem x (C V) → (P₀ x ↔ Q₀ x)) : Event V Q₀ := by
  obtain ⟨B,b,e⟩ := a
  exact ⟨_,b,fun _ m => (e _ m).trans (h _ m)⟩

theorem Event.neg (a : Event V P₀) : Event V (fun x => ¬ P₀ x) := by
  obtain ⟨A,b,e⟩ := a
  obtain ⟨B,d⟩ := V.cut (C V) (V.env A) (fun s => ¬ V.mem (s 0) (s 1)) (by int16410)
  change ∀ x, V.mem x B ↔ V.mem x (C V) ∧ ¬ V.mem x A at d
  exact ⟨_,⟨fun _ m => ((d _).mp m).1,fun _ h => h.2.2.1 _ _ (b.2 _ h) d⟩,
    fun _ m => (d _).trans ((and_iff_right m).trans (not_congr (e _ m)))⟩

theorem Event.both (a : Event V P₀) (b : Event V Q₀) : Event V (fun x => P₀ x ∧ Q₀ x) := by
  obtain ⟨A,h,e⟩ := a
  obtain ⟨B,j,d⟩ := b
  obtain ⟨Z,l⟩ := V.cut A (V.env B) (fun s => V.mem (s 0) (s 1)) (by int16410)
  change ∀ x, V.mem x Z ↔ V.mem x A ∧ V.mem x B at l
  exact ⟨_,⟨fun _ m => h.1 _ ((l _).mp m).1,fun _ u => u.2.2.2.1 _ _ _ (h.2 _ u) (j.2 _ u) l⟩,
    fun _ m => (l _).trans (and_congr (e _ m) (d _ m))⟩

theorem Event.imp (a : Event V P₀) (b : Event V Q₀) : Event V (fun x => P₀ x → Q₀ x) :=
  (a.both b.neg).neg.agree fun _ _ => ⟨fun n p => Classical.byContradiction fun z =>
    n ⟨p,z⟩,fun f q => q.2 (f q.1)⟩

theorem constant_event (V : ZFCModel.{0}) (R : Prop) : Event V (fun _ => R) := by
  have d : Event V (fun _ => True) := by
    have u : COpen V (C V) := ⟨refl _,fun _ _ => ⟨_,V.laws.infinity.1.1,fun _ m _ => m⟩⟩
    exact ⟨_,⟨u.1,fun _ s => s.2.1 _ u⟩,fun _ m => iff_true_intro m⟩
  by_cases h : R
  · exact d.agree fun _ _ => (iff_true_intro h).symm
  exact d.neg.agree fun _ _ => iff_of_false (fun k => k trivial) h

theorem bit_event (V : ZFCModel.{0}) (i : V.obj) : Event V (fun x => V.mem i x) := by
  obtain ⟨B,b⟩ := V.cut (C V) (V.env i) (fun s => V.mem (s 1) (s 0)) (by int16410)
  change ∀ x, V.mem x B ↔ V.mem x (C V) ∧ V.mem i x at b
  have op : COpen V B := by
    refine ⟨fun _ h => ((b _).mp h).1,?_⟩
    intro x m
    obtain ⟨h,t⟩ := (b _).mp m
    exact ⟨_,V.laws.infinity.1.2 _ ((V.laws.power_spec _ _).mp h i t),
      fun _ v e => (b _).mpr ⟨v,(e _ (end_mem V i)).mp t⟩⟩
  exact ⟨_,⟨op.1,fun _ m => m.2.1 _ op⟩,fun _ t => (b _).trans (and_iff_right t)⟩

end IU13B2.Dyadic.InternalTree.Rise
