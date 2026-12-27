import DGTail

/-! An unbounded sequence of finite signed tests with tight low tracks
suffices. No coherence maps or group elements are supplied by the tests. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
variable (T : Trees) (e : Tolerances)

def tightTests :=
  ∃ (f : ℕ → ℕ) (j k : ∀ m : ℕ, Row T (f m + 1)), Tendsto f atTop atTop ∧
    ∀ t : ℕ, ∃ N : ℕ, ∀ᶠ m in atTop, ∃ ht : t+1 ≤ Variable.rank T (f m),
      highCompare T e ht (j m) (k m) (cut (bits T) (f m+1)) 1 ∧
      quiet T e ht (j m) (k m) N

theorem simultaneous {n d t : ℕ} (hd : d ≤ t) (ht : t+1 ≤ Variable.rank T n)
    (j k : Row T (n+1)) {g f : Branch.Vector} (hg : present T n t g) (hf : present T n d f)
    (he : responds T ht j k g) (he' : responds T ((Nat.succ_le_succ hd).trans ht) j k f) :
    rho d g = f := by
  let h := Nat.succ_le_succ hd
  have hh := congrArg (lower T h (ht.trans (inc T n))) he
  rw [predecessor,lower_row,lower_row] at hh
  exact detect_move T ((h.trans ht).trans (inc T n))
    (include_old (project_group hd hg)) (include_old hf) _ (hh.symm.trans he')

theorem extract_tests (h : tightTests T e) : HasBranch T := by
  obtain ⟨f,j,k,_,hs⟩ := h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let good (t : ℕ) (g : Branch.Vector) (m : ℕ) :=
    ∃ ht : t+1 ≤ Variable.rank T (f m), present T (f m) t g ∧ parity g = 1 ∧
      responds T ht (j m) (k m) g
  have hg (t : ℕ) : ∃ g : Branch.Vector, ∀ᶠ m in u, good t g m := by
    obtain ⟨N,hN⟩ := hs t
    let U := {g // present T N t g}
    let : Finite U := (group_bound T N t).1
    have hv : ∀ᶠ m in atTop, ∃ g : U, good t g.val m := by
      filter_upwards [hN] with m hm
      obtain ⟨ht,hi,hl⟩ := hm
      obtain ⟨g,hg,hp,he⟩ := (actual_signed T e ht _ _ _ 1).mp hi
      have hh := (quiet_iff T e ht _ _ hg hp he N).mp hl
      exact ⟨⟨g,hh⟩,ht,hg,hp,he⟩
    obtain ⟨g,hg⟩ := (Ultrafilter.eventually_exists_iff
      (f:=u) (P:=fun g : U => good t g.val)).mp (hv.filter_mono (Ultrafilter.of_le _))
    exact ⟨g.val,hg⟩
  choose g hh using hg
  apply (odd_iff T).mp
  refine ⟨g,?_,?_,?_⟩
  · intro t
    obtain ⟨m,_,hv,_⟩ := (hh t).exists
    exact (level_iff T t _).mpr ⟨_,hv⟩
  · intro d t hd
    obtain ⟨m,⟨ht,hg,_,he⟩,_,hf,_,he'⟩ := ((hh t).and (hh d)).exists
    exact simultaneous T hd ht (j m) (k m) hg hf he he'
  · intro t
    obtain ⟨m,_,_,hp,_⟩ := (hh t).exists
    exact hp

end ToralAbC.Nested.DualGauge
