import HostCategory
import Mathlib.Topology.MetricSpace.PiNat

/-! Uniform covering numbers and the necessary direction of Theorem 17.10.1. -/
namespace IU17101

open Filter Topology
open scoped Cardinal

/-- Nets have centres in the guest. Repetitions are allowed. -/
def HasNet (G : MG) (r : ℝ) (m : ℕ) : Prop :=
  ∃ t : Fin m → G, ∀ x : G, ∃ j, dist x (t j) < r

def UniformTB (C : Set MG) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ m : ℕ, ∀ G ∈ C, HasNet G r m

def CommonHost (C : Set MG) : Prop :=
  ∃ H : MG, CompactSpace H ∧ ∀ G ∈ C, Receives H G

theorem HasNet.mono {G : MG} {r s : ℝ} {n m : ℕ} (h : HasNet G r n)
    (hrs : r ≤ s) (hnm : n ≤ m) : HasNet G s m := by
  obtain ⟨t, ht⟩ := h
  refine ⟨fun j => if hj : j.val < n then t ⟨j.val, hj⟩ else 1, ?_⟩
  intro x
  obtain ⟨j, hj⟩ := ht x
  refine ⟨Fin.castLE hnm j, ?_⟩
  simpa only [Fin.val_castLE, dite_eq_left j.isLt] using hj.trans_le hrs

theorem compact_net (G : MG) [CompactSpace G] {r : ℝ} (hr : 0 < r) :
    ∃ m, HasNet G r m := by
  obtain ⟨S, _, hS, hcover⟩ := (isCompact_univ (X := G)).finite_cover_balls hr
  let _ := hS.fintype
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S, fun j => (e.symm j).val, ?_⟩
  intro x
  obtain ⟨c, hc, h⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ x))
  exact ⟨e ⟨c, hc⟩, by simpa using Metric.mem_ball.mp h⟩

theorem HasNet.pull {G H : MG} {r : ℝ} {m : ℕ} (h : HasNet H (r / 2) m)
    (hf : Receives H G) : HasNet G r m := by
  classical
  obtain ⟨t, ht⟩ := h
  obtain ⟨f, hfi⟩ := hf
  let good (j : Fin m) (x : G) := dist (f x) (t j) < r / 2
  let u (j : Fin m) := if hj : ∃ x, good j x then hj.choose else (1 : G)
  refine ⟨u, fun x => ?_⟩
  obtain ⟨j, hj⟩ := ht (f x)
  have he : ∃ y, good j y := ⟨x, hj⟩
  have hu : good j (u j) := by simpa only [u, dite_eq_left he] using he.choose_spec
  refine ⟨j, ?_⟩
  rw [← hfi.dist_eq]
  exact (dist_triangle_right _ _ (t j)).trans_lt ((add_lt_add hj hu).trans_eq (add_halves r))

theorem commonHost_uniform {C : Set MG} (h : CommonHost C) : UniformTB C := by
  obtain ⟨H, hc, he⟩ := h
  intro r hr
  obtain ⟨m, hm⟩ := compact_net H (half_pos hr)
  exact ⟨m, fun G hG => hm.pull (he G hG)⟩

noncomputable def rad (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem rad_pos (n : ℕ) : 0 < rad n := pow_pos one_half_pos n
theorem rad_zero : rad 0 = 1 := pow_zero _
theorem rad_anti : Antitone rad := fun _ _ h =>
  pow_le_pow_of_le_one one_half_pos.le one_half_lt_one.le h
theorem rad_limit : Tendsto rad atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one

def ProfileClass (g : ℕ → ℕ) : Set MG :=
  {G | CompactSpace G ∧ ∀ n, HasNet G (rad n) (g n)}

theorem profile_uniform (g : ℕ → ℕ) : UniformTB (ProfileClass g) := by
  intro r hr
  obtain ⟨n, hn⟩ := (rad_limit.eventually_lt_const hr).exists
  exact ⟨g n, fun _ hG => (hG.2 n).mono hn.le le_rfl⟩

end IU17101
