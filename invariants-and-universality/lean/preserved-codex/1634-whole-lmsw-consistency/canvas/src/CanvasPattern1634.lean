import CanvasReach1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}

structure Target (V : ZFCModel.{0}) where
  S : V.obj
  D : V.obj
  P : V.obj
  F : V.obj
  E : V.obj

namespace Target
variable (a : Target V)

def contains (p : V.obj) :=
  V.sub (stages V p) a.S ∧ V.sub (vertices V p) a.D ∧
  Agree V (stages V p) (vertices V p) (ink V p) a.P ∧
  (∀ x y, V.mem x (vertices V p) → V.mem y (vertices V p) → V.atPair a.F x y) ∧
  Agree V (vertices V p) (vertices V p) (bits V p) a.E

def present (p x : V.obj) := V.mem x a.D ∧ V.mem x (vertices V p)

def correct (p : V.obj) :=
  V.sub a.S (stages V p) ∧
  (∀ i x, V.mem i a.S → a.present p x → (V.atPair (ink V p) i x ↔ V.atPair a.P i x)) ∧
  ∀ x y, a.present p x → a.present p y → V.atPair a.F x y →
    (V.atPair (bits V p) x y ↔ V.atPair a.E x y)

def through (p r : V.obj) := ∀ x, V.mem x a.D → V.mem x r → V.mem x (vertices V p)

structure Ready (g : System V) : Prop where
  stages : Region V a.S g.T
  vertices : Region V a.D V.omegaTwo
  marks : ∀ i x, V.mem i a.S → V.mem x a.D → V.atPair a.P i x → V.atPair g.R i x
  overlaps : ∀ i j x, V.mem i a.S → V.mem j a.S → i ≠ j →
    V.atPair g.R i x → V.atPair g.R j x → V.mem x a.D
  double : ∀ i j x y, V.mem i a.S → V.mem j a.S → i ≠ j → V.mem x a.D → V.mem y a.D →
    V.atPair a.P i x → V.atPair a.P i y → V.atPair a.P j x → V.atPair a.P j y → V.atPair a.F x y
  source : ∀ i x y, V.mem i a.S → V.mem x a.D → V.mem y a.D →
    V.atPair a.P i x → V.atPair a.P i y → V.atPair a.F x y →
    ∃ p, g.full.valid p ∧ a.contains p ∧ V.atPair (ink V p) i x ∧ V.atPair (ink V p) i y

theorem presentDP : Internal2 V a.present := fun u v =>
  (DP.mem v (DF.const _ _)).both (DP.mem v (vtDF V u))

theorem throughDP : Internal2 V a.through := by
  intro X C p r u v
  apply DP.every
  apply DP.imp (DP.mem (DF.here _) (DF.const _ _))
  apply DP.imp (DP.mem (DF.here _) v.up)
  exact DP.mem (DF.here _) (vtDF V u.up)

theorem correctDP : Internal2 V (fun p _ => a.correct p) := by
  intro X C p r u _
  apply DP.both (DP.sub (DF.const _ _) (stDF V u))
  apply DP.both
  · apply DP.every
    apply DP.every
    apply DP.imp (DP.mem (DF.here _).up (DF.const _ _))
    apply DP.imp (a.presentDP u.up.up (DF.here _))
    apply DP.iff (DP.atPair (inkDF V u.up.up) (DF.here _).up (DF.here _))
    slots1634
  apply DP.every
  apply DP.every
  apply DP.imp (a.presentDP u.up.up (DF.here _).up)
  apply DP.imp (a.presentDP u.up.up (DF.here _))
  apply DP.imp (DP.atPair (DF.const _ _) (DF.here _).up (DF.here _))
  apply DP.iff (DP.atPair (bitsDF V u.up.up) (DF.here _).up (DF.here _))
  slots1634

variable {a}

theorem stronger (c : a.correct p) (h : a.through p r) (l : a.contains t)
    (w : Strong V t q) (s : V.sub (vertices V q) r) : Strong V p q := by
  have st : V.sub (stages V q) a.S := fun _ m => l.1 _ (w.1 _ m)
  have d (x) (m : V.mem x (vertices V q)) : a.present p x :=
    ⟨l.2.1 _ (w.2.1 _ m),h _ (l.2.1 _ (w.2.1 _ m)) (s _ m)⟩
  refine ⟨fun _ m => c.1 _ (st _ m),fun _ m => (d _ m).2,?_,?_⟩
  · intro i x u v
    exact (c.2.1 _ _ (st _ u) (d _ v)).trans
      ((l.2.2.1 _ _ (w.1 _ u) (w.2.1 _ v)).symm.trans (w.2.2.1 _ _ u v))
  intro x y u v
  exact (c.2.2 _ _ (d _ u) (d _ v) (l.2.2.2.1 _ _ (w.2.1 _ u) (w.2.1 _ v))).trans
    ((l.2.2.2.2 _ _ (w.2.1 _ u) (w.2.1 _ v)).symm.trans (w.2.2.2 _ _ u v))

theorem prior_correct (c : a.correct p) (h : a.through p r)
    (w : Strong V q p) (s : V.sub (vertices V q) r) :
    a.correct q ∧ a.through q r := by
  have d (x) (m : a.present q x) : a.present p x := ⟨m.1,h _ m.1 (s _ m.2)⟩
  exact ⟨⟨fun _ l => w.1 _ (c.1 _ l),
    fun _ _ i m => (w.2.2.1 _ _ (c.1 _ i) (d _ m).2).trans (c.2.1 _ _ i (d _ m)),
    fun _ _ i j l => (w.2.2.2 _ _ (d _ i).2 (d _ j).2).trans (c.2.2 _ _ (d _ i) (d _ j) l)⟩,
    fun _ l t => w.2.1 _ (h _ l t)⟩
end Target
end Canvas
end
end IU1634.Native
