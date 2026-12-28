import CanvasRoster1634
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

structure Plan (V : ZFCModel.{0}) where
  T : V.obj
  R : V.obj
  S : V.obj
  W : V.obj
  X : V.obj
  F : V.obj
  prepared : Prepared V T
  rows : Rows V T R S
  colours : V.Map W V.omegaTwo V.omegaTwo
  labels : ∀ z x, V.mem z V.omegaTwo → V.mem x V.omegaTwo → V.atPair S z x → V.ev W z = x
  size : V.AtMost X T
  tiles : ∀ p, V.mem p X ↔ Raw V T R p
  table : Books V T X F

theorem plan (g : Prepared V T) : ∃ A : Plan V, A.T = T := by
  obtain ⟨R,S,h⟩ := g.2.2.2.2.2
  obtain ⟨X,l,u⟩ := raw_set g.1 g.2.2.2.2.1 R
  obtain ⟨F,m⟩ := books g.1 g.2.2.2.2.1 l
  obtain ⟨W,s,t⟩ := colour h
  exact ⟨⟨T,R,S,W,X,F,g,h,s,t,l,u,m⟩,rfl⟩

namespace Plan
variable (a : Plan V)

def key (x y : V.obj) := V.ordered (V.ev a.W x) (V.ev a.W y)

def hit (i k p : V.obj) := ∃ t, V.mem t a.X ∧ Strong V p t ∧ Offers V a.F i k t

def earlier (H z q : V.obj) := V.mem q a.X ∧ V.atPair H z q

def barred (H z i k q : V.obj) :=
  ∀ t, a.earlier H z t → Strong V t q → ¬a.hit i k t

def test (H z i k p : V.obj) (b : Prop) :=
  ∃ q, a.earlier H z q ∧ Strong V p q ∧ ((b ∧ a.hit i k q) ∨ (¬b ∧ a.barred H z i k q))

def law (H z i x y p : V.obj) :=
  a.test H z i (a.key x y) p (V.atPair (bits V p) x y)

def rule (H r p : V.obj) :=
  V.sub (vertices V p) r ∧
  ∀ z, V.mem z r → ∀ i y, V.mem y (V.succ z) →
    V.atPair (ink V p) i z → V.atPair (ink V p) i y →
    a.law H z i z y p ∧ a.law H z i y z p

theorem hitDP : Internal3 V a.hit := by
  intro X C i k p d e f
  apply DP.some
  refine (DP.mem (DF.here _) (DF.const _ _)).both ((strongDP V f.up (DF.here _)).both ?_)
  apply DP.some
  exact (DP.atPair (DF.const _ _) (DF.here _) d.up.up).both
    (DP.atPair (DF.here _) e.up.up (DF.here _).up)

theorem earlierDP : Internal3 V a.earlier := by
  intro X C H z q d e f
  exact (DP.mem f (DF.const _ _)).both (DP.atPair d e f)

theorem lawDP {I : Type} {C : V.Ctx I} {H z i x y p : I → V.obj}
    (l : DF C H) (r : DF C z) (d : DF C i) (u : DF C x) (v : DF C y) (w : DF C p) :
    DP C (fun s => a.law (H s) (z s) (i s) (x s) (y s) (p s)) := by
  have k := ((DF.const _ a.W).ev u).ordered ((DF.const _ a.W).ev v)
  apply DP.some
  refine (a.earlierDP l.up r.up (DF.here _)).both ((strongDP V w.up (DF.here _)).both ?_)
  apply DP.either
  · exact (DP.atPair (bitsDF V w.up) u.up v.up).both (a.hitDP d.up k.up (DF.here _))
  apply DP.both (DP.atPair (bitsDF V w.up) u.up v.up).neg
  apply DP.every
  exact (a.earlierDP l.up.up r.up.up (DF.here _)).imp
    ((strongDP V (DF.here _) (DF.here _).up).imp (a.hitDP d.up.up k.up.up (DF.here _)).neg)

theorem ruleDP : Internal3 V a.rule := by
  intro X C H r p e d w
  apply DP.both (DP.sub (vtDF V w) d)
  apply DP.every
  apply DP.imp (DP.mem (DF.here _) d.up)
  apply DP.every
  apply DP.every
  apply DP.imp (DP.mem (DF.here _) (DF.here _).up.up.succ)
  apply DP.imp (DP.atPair (inkDF V w.up.up.up) (DF.here _).up (DF.here _).up.up)
  apply DP.imp (DP.atPair (inkDF V w.up.up.up) (DF.here _).up (DF.here _))
  exact (a.lawDP e.up.up.up (DF.here _).up.up (DF.here _).up
    (DF.here _).up.up (DF.here _) w.up.up.up).both
    (a.lawDP e.up.up.up (DF.here _).up.up (DF.here _).up
      (DF.here _) (DF.here _).up.up w.up.up.up)
end Plan
end Canvas
end
end IU1634.Native
