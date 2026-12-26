import JumpLimit

open Set Filter Function TopologicalSpace MeasureTheory
open scoped Topology
open InvariantsUniversality.LeastSupports.IdealField

namespace InvariantsUniversality.LeastSupports.IdealJumpPortable

/-- The reference parameter is chosen once. Every later patch limit
uses that same parameter and the same infinite cell map. -/
theorem fuse {J : Set ℕ} (hJ : J = {0} ∨ J = univ)
    {Y P : Type} [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : ℕ ≃ (J × ℕ) × ℕ} (a : Plan e Y P) :
    ∃ r, Copy r ∧ ∀ j, ∃ y ∈ a.tag j, ∀ x,
      (r (a.route j x),y) ∈ projectionAt a.W emptyWord := by
  classical
  let adv (n : ℕ) (l : Frame a n) := Classical.choice (step_exists hJ l)
  let l := run a adv
  let t (n : ℕ) := adv n (l n)
  let s (n : ℕ) := (t n).s
  let k (n : ℕ) := (t n).k
  let A (n : ℕ) := (l n).base
  have up (n : ℕ) : (l n).cap ≤ (s n).2.1 := (le_max_right _ _).trans (t n).high
  have cap (n : ℕ) : (l (n+1)).cap = k n+1 := (t n).cap
  have mon : Monotone (fun n => (l n).cap) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [cap]
    exact ((up n).trans (t n).mark).trans (Nat.le_succ _)
  have later (n m : ℕ) (h : n < m) : k n < (s m).2.1 := by
    change k n + 1 ≤ _
    rw [← cap]
    exact (mon h).trans (up m)
  obtain ⟨d,hd⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
    (fun n => (t n).sub) (fun n => (l n).ne) (l 0).clopen.isClosed.isCompact
    (fun n => (l n).clopen.isClosed)
  have mem : ∀ n, d ∈ A n := mem_iInter.1 hd
  obtain ⟨r,hr,hi,he,hlim⟩ := cell_limit e (fun n x => (l n).cols d ((l n).idx x))
    s k d (fun _ => rfl) (fun n => (t n).read d) (fun n => (t n).cell)
    (fun n => (le_max_left _ _).trans (t n).high)
    (fun n => (t n).bit d (mem (n+1))) later
  exact ⟨r,⟨hr,hi,he⟩,patch_limit adv r d mem hlim⟩

end InvariantsUniversality.LeastSupports.IdealJumpPortable
