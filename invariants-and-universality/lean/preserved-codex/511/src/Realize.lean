import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Countable realization for the elementary extension in the proof of
`ind:thm:class` (Independent-Classes.tex, lines 60–66 and 105–108). -/

open Filter

namespace IU.Ch5

variable {M A D K : Type} [Nonempty M] [Countable K]

/-- Realize countably many finitely satisfiable requirements over parameters
in the ultrapower. At coordinate n take the largest feasible initial segment
of the requirements with length at most n. -/
theorem realizeOver (y0 : D → ℕ → M) (pred : K → (D → M) → (A → M) → Prop)
    (h : ∀ s : Finset K, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ∃ x, ∀ k ∈ s, pred k (fun d => y0 d n) x) :
    ∃ y : A → ℕ → M, ∀ k, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      pred k (fun d => y0 d n) (fun a => y a n) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat K
  let seg (m : ℕ) := ((Set.finite_lt_nat m).preimage he.injOn).toFinset
  have mem (k : K) (m : ℕ) : k ∈ seg m ↔ e k < m := Set.Finite.mem_toFinset _
  let feasible (n m : ℕ) := ∃ x, ∀ k ∈ seg m, pred k (fun d => y0 d n) x
  let bound (n : ℕ) := Nat.findGreatest (feasible n) n
  have ok (n : ℕ) : feasible n (bound n) := by
    apply Nat.findGreatest_spec (Nat.zero_le n)
    exact ⟨fun _ => Classical.arbitrary M, fun k hk =>
      False.elim (Nat.not_lt_zero _ ((mem k 0).mp hk))⟩
  choose x hx using ok
  refine ⟨fun a n => x n a, fun k => ?_⟩
  have grow : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), e k + 1 ≤ n :=
    (eventually_ge_atTop _).filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [grow, h (seg (e k + 1))] with n hn hn'
  have hb : e k + 1 ≤ bound n := Nat.le_findGreatest hn (show feasible n (e k + 1) from hn')
  exact hx n k ((mem k _).mpr hb)

/-- Realize a countable diagram whose finite parts hold in the base model. -/
theorem realize (pred : K → (A → M) → Prop)
    (h : ∀ s : Finset K, ∃ x, ∀ k ∈ s, pred k x) :
    ∃ y : A → ℕ → M, ∀ k, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), pred k (fun a => y a n) :=
  realizeOver (fun (_ : Unit) (_ : ℕ) => Classical.arbitrary M) (fun k _ => pred k)
    (fun s => Eventually.of_forall fun _ => h s)

end IU.Ch5

#print axioms IU.Ch5.realizeOver
#print axioms IU.Ch5.realize
