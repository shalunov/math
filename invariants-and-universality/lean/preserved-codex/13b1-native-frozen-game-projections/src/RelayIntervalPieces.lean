import RelayProjectWorld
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

def closedTests (V : ZFCModel.{0}) (A : V.obj) :=
  ∀ O f, COpen V O → ContinuousBits V f →
    (∀ x, V.mem x (C V) → ¬V.mem x O → Eventual V V.omega x → V.app f x = V.empty) →
    Event V (fun x => ¬V.mem x O ∧ V.atPair A x (V.app f x))

theorem open_event (p : COpen V A) : Event V (fun x => V.mem x A) :=
  ⟨A,⟨p.1,fun _ h => h.2.1 _ p⟩,fun _ _ => Iff.rfl⟩

theorem closedTests.cantor (t : ContinuousTests V A) : closedTests V A := by
  intro O f h c _
  obtain ⟨B,w⟩ := V.cut (C V) (push A (V.env f))
    (fun s => ∃ y, V.atPair (s 2) (s 0) y ∧ V.atPair (s 1) (s 0) y) (by int16410)
  have e : TraceOf V A f B := by
    intro x
    refine (w x).trans (and_congr_right fun i => ?_)
    exact ⟨fun ⟨_,p,q⟩ => (map_at c.1 p).symm ▸ q,fun m => ⟨_,(c.1.2 _ i).2,m⟩⟩
  exact (open_event h).neg.both ⟨B,t _ c _ e,fun x m => (e x).trans (and_iff_right m)⟩

theorem closedTests.part (t : closedTests V A) (c : ContinuousCover V r g H)
    (o : ZeroRule V g) (m : V.mem j V.omega)
    (b : PartOf V V.omega (C V) A H r j B) : BorelC V B := by
  obtain ⟨z,u,l⟩ := c.2 _ m
  obtain ⟨O,w⟩ := V.cut (C V) (push V.omega (push (C V) (push r (V.env j))))
    (fun s => ¬ Piece V (s 1) (s 2) (s 3) (s 4) (s 0)) (by apply D.neg; apply piece_def)
  change ∀ x, V.mem x O ↔ V.mem x (C V) ∧ ¬ Piece V V.omega (C V) r j x at w
  have op : COpen V O := by
    refine ⟨fun _ h => ((w _).mp h).1,?_⟩
    intro x i
    obtain ⟨k,d,h⟩ := u _ ((w _).mp i).2
    exact ⟨_,d,fun _ y l => (w _).mpr ⟨y,h _ l⟩⟩
  have eq (x) (a : V.mem x (C V)) : ¬V.mem x O ↔ Piece V V.omega (C V) r j x := by
    rw [w,and_iff_right a,not_not]
  obtain ⟨Y,y,k⟩ := t _ _ op z fun x a p e => (l _ a ((eq _ a).mp p)).1.trans (o _ a e)
  have YB : Y = B := by
    apply V.laws.ext
    intro x
    rw [part_iff c m b]
    by_cases a : V.mem x (C V)
    · exact (k _ a).trans ((and_congr_left' (eq _ a)).trans (and_iff_right a).symm)
    exact ⟨fun i => (a (y.1 _ i)).elim,fun i => (a i.1).elim⟩
  exact YB ▸ y

end IU13B2.Dyadic.InternalTree.Loom
