import FragPick
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open IU11121.Hull

def Test (V : ZFCModel.{0}) (φ : Formula) (H t x : V.obj) :=
  Trace V H (V.ordered x t) φ

theorem test_def (V : ZFCModel.{0}) (φ : Formula) (H t x : Nat) :
    V.D (fun s => Test V φ (s H) (s t) (s x)) := by
  refine D.congr (P := fun s => ∃ w, w = V.ordered (s x) (s t) ∧ Trace V (s H) w φ) ?_
    (fun _ => by simp [Test])
  apply D.some
  exact (D.orderedEq V 0 (x+1) (t+1)).both (trace_def V φ (H+1) 0)

def Challenge (V : ZFCModel.{0}) (φ : Formula) (H i x : V.obj) :=
  ∃ t v, i = V.ordered t v ∧ (Test V φ H t x → ∀ y, V.mem y H → Test V φ H t y)

theorem challenge_def (V : ZFCModel.{0}) (φ : Formula) (H i x : Nat) :
    V.D (fun s => Challenge V φ (s H) (s i) (s x)) := by
  unfold Challenge
  apply D.some
  apply D.some
  apply (D.orderedEq V (i+2) 1 0).both
  apply (test_def V φ (H+2) 1 (x+2)).imp
  apply D.every
  exact (D.atom V 0 (H+3)).imp (test_def V φ (H+3) 2 0)

def Counter (V : ZFCModel.{0}) (H : V.obj) (φ : Formula) (A : V.obj) :=
  ∀ s : Nat → V.obj, (∀ i, V.mem (s i) A) →
    (∀ x, V.mem x A → Sat V H (push x s) φ) → ∀ x, V.mem x H → Sat V H (push x s) φ

theorem counter (h : Universe V k χ H) (φ : Formula) : Enough V H (Counter V H φ) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨f,r⟩ := V.relate T H (V.env H) (fun s => Challenge V φ (s 2) (s 0) (s 1))
    (challenge_def V φ 5 0 1)
  change V.Rel T H f (Challenge V φ H) at r
  have p := pick t r (by
    intro i j m _
    by_cases a : ∀ y, V.mem y H → Test V φ H i y
    · exact ⟨_,m,i,j,rfl,fun _ => a⟩
    push Not at a
    obtain ⟨x,u,w⟩ := a
    exact ⟨_,u,i,j,rfl,fun b => (w b).elim⟩)
  apply ((tuples h).both p).apply
  intro A _ b s m k x hx
  obtain ⟨u,d,l⟩ := tuple b.1 (width φ) s m
  obtain ⟨z,e,u',v',a,r⟩ := b.2 u u d d
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) a
  exact (trace_iff φ (pushed l x)).mp (r ((trace_iff φ (pushed l z)).mpr (k _ e)) _ hx)

end IU13B2.Dyadic.Fragment
