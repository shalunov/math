import TreeNonElementary
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
namespace SyntaxAll

abbrev Property := (M : ZFCModel.{0}) → (Nat → M.obj) → Prop

def Uniform (P : Property) := ∃ φ : Formula, ∀ M s, φ.holds M.mem s ↔ P M s

variable {P₀ Q₀ : Property}

theorem change (h : Uniform P₀) (e : ∀ M s, P₀ M s ↔ Q₀ M s) : Uniform Q₀ := by
  obtain ⟨_,b⟩ := h
  exact ⟨_,fun M s => (b M s).trans (e M s)⟩

theorem con (h : Uniform P₀) (k : Uniform Q₀) : Uniform (fun M s => P₀ M s ∧ Q₀ M s) := by
  obtain ⟨p,a⟩ := h
  obtain ⟨q,b⟩ := k
  exact ⟨both p q,fun M s => (holds_both _ _ _ _).trans (and_congr (a M s) (b M s))⟩

theorem dis (h : Uniform P₀) (k : Uniform Q₀) : Uniform (fun M s => P₀ M s ∨ Q₀ M s) := by
  obtain ⟨p,a⟩ := h
  obtain ⟨q,b⟩ := k
  exact ⟨either p q,fun M s => (holds_either _ _ _ _).trans (or_congr (a M s) (b M s))⟩

theorem cond (h : Uniform P₀) (k : Uniform Q₀) : Uniform (fun M s => P₀ M s ↔ Q₀ M s) := by
  obtain ⟨p,a⟩ := h
  obtain ⟨q,b⟩ := k
  exact ⟨iffF p q,fun M s => (holds_iff _ _ _ _).trans (iff_congr (a M s) (b M s))⟩

theorem toF (h : Uniform P₀) (k : Uniform Q₀) : Uniform (fun M s => P₀ M s → Q₀ M s) := by
  obtain ⟨p,a⟩ := h
  obtain ⟨q,b⟩ := k
  exact ⟨.imp p q,fun M s => imp_congr (a M s) (b M s)⟩

theorem notF (h : Uniform P₀) : Uniform (fun M s => ¬ P₀ M s) := by
  obtain ⟨p,a⟩ := h
  exact ⟨.imp p .bot,fun M s => not_congr (a M s)⟩

theorem allF {P : (M : ZFCModel.{0}) → (Nat → M.obj) → M.obj → Prop}
    (h : Uniform (fun M s => P M (fun i => s (i+1)) (s 0))) :
    Uniform (fun M s => ∀ x, P M s x) := by
  obtain ⟨p,a⟩ := h
  exact ⟨.all p,fun M s => forall_congr' fun x => a M (push x s)⟩

theorem exF {P : (M : ZFCModel.{0}) → (Nat → M.obj) → M.obj → Prop}
    (h : Uniform (fun M s => P M (fun i => s (i+1)) (s 0))) :
    Uniform (fun M s => ∃ x, P M s x) := by
  obtain ⟨p,a⟩ := h
  exact ⟨ex p,fun M s => (holds_ex _ _ p).trans (exists_congr fun x => a M (push x s))⟩

theorem memF (i j : Nat) : Uniform (fun M s => M.mem (s i) (s j)) :=
  ⟨.mem i j,fun _ _ => Iff.rfl⟩

theorem eqF (i j : Nat) : Uniform (fun _ s => s i = s j) :=
  ⟨.eq i j,fun _ _ => Iff.rfl⟩

theorem pairF (i j k : Nat) : Uniform (fun M s => s k = M.ordered (s i) (s j)) :=
  ⟨ordered i j k,fun M s => holds_ordered _ s M.laws _ _ _⟩

theorem entryF (i j k : Nat) : Uniform (fun M s => M.atPair (s i) (s j) (s k)) :=
  ⟨entry i j k,fun M s => holds_entry _ s M.laws _ _ _⟩

theorem subF (i j : Nat) : Uniform (fun M s => M.sub (s i) (s j)) :=
  ⟨subset i j,fun _ _ => Iff.rfl⟩

macro "packetFO" : tactic => `(tactic|
  repeat first | apply memF | apply eqF | apply entryF | apply pairF | apply subF | apply con
               | apply dis | apply cond | apply notF | apply toF | apply exF | apply allF)

theorem tailF (o x n : Nat) : Uniform (fun M s => Tail M (s o) (s x) (s n)) := by
  unfold Tail
  packetFO
end SyntaxAll

end IU13B2.Dyadic.InternalTree
