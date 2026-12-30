import FirstJump.Internal.Estimates.Selector

/-! Remove the outer cylinder at finite depth. The starting cost may
depend on depth, while neither the starting cost nor the drift
coefficient in the unrestricted problem depends on the selector. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open Dyad
variable {c r d n k : N M} {F U : N M → Dyad M}

def startDepth (c k : N M) := plus (ev c) (S k)
def rejectLevel (c k : N M) (m : Fn M) :=
  S (plus (m (startDepth c k)) (S k))

theorem small_at_depth (u : InternalSeq U) (h : Steps 0 c U)
    (m : Fn M) (e : U (startDepth c k) ≤ ⟨m (startDepth c k),n⟩)
    (t : rejectLevel c k m ≤ n) (i : N M) (l : startDepth c k ≤ i) :
    U i ≤ unit k := by
  have a := bound u h (zle _) l
  have f : (⟨m (startDepth c k),n⟩ : Dyad M) < unit (S k) :=
    vanishes (le_of_lt (Sle.mp t))
  have g : tail c (startDepth c k) < unit (S k) := vanishes (refl _)
  exact le_le a.1 (le_le (mono (le_le e (le_of f)) (le_of g)) (two_halves _))

theorem reject_one (v : InternalSeq F) {c' : N M} (g : Steps r c' F)
    (u : InternalSeq U) (h : Steps 0 c U)
    (drop : ∀ i, F i ≤ U i)
    (m : Fn M) (e : U (startDepth c (S k)) ≤ ⟨m (startDepth c (S k)),n⟩)
    (t : rejectLevel c (S k) m ≤ n) : Under r c' F (unit k) := by
  apply (under_iff v g).mpr
  have lt : unit (S k) < unit k := by
    change pow k < stretch 1 (S k)
    rw [stretch_s]
    simpa only [p0,pow] using strictR (pow k) (pow_pos k)
  exact ⟨_,lt,_,fun i l => le_le (drop i) (small_at_depth u h m e t i l)⟩

/-- Both k and n are internal. The positive level threshold is a closed
term independent of q.k, q.l, q.table, and x. The restricted-stage cost
C q may grow arbitrarily with the prefix length. -/
theorem reject_all (Z : Real M → Real M) (r c : N M) (C : Selector M → N M)
    (m : Fn M) (F U : N M → Real M → Selector M → N M → Dyad M)
    (s : ∀ n, 1 ≤ n → ∀ x q, InternalSeq (F n x q) ∧ Steps r (C q) (F n x q))
    (drop : ∀ n, 1 ≤ n → ∀ x q d, F n x q d ≤ U n x q d)
    (u : ∀ n, 1 ≤ n → ∀ x q, q.Matches Z → InternalSeq (U n x q) ∧
      Steps 0 c (U n x q) ∧ ∀ d, U n x q d ≤ ⟨m d,n⟩)
    (k : N M) :
    ∀ n, rejectLevel c (S k) m ≤ n → ∀ x q, q.Matches Z →
      Under r (C q) (F n x q) (unit k) := by
  intro n hn x q hq
  have p : 1 ≤ n := ll (monoS (zle _)) hn
  obtain ⟨g,h⟩ := s n p x q
  obtain ⟨a,b,e⟩ := u n p x q hq
  exact reject_one g h a b (drop n p x q) m (e _) hn

end FirstJump.Internal.Estimates
