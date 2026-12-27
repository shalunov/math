import DDRounds

/-! Characterize ill-founded trees by actual displaced-clock forecasts.
Only the first permitted stage may depend on the tested coordinate.
No cutoff, latent action, equality of digits or prescribed phase is part
of the recursive prediction test. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Descent.Dual
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open DualGauge
variable (T : Trees) (e : Tolerances) {n t : ℕ}

variable {N : ℕ}

theorem present_add {g : Branch.Vector} (hg : present T N t g) (d : ℕ) :
    present T (N+d) t g := by
  induction d with
  | zero => exact hg
  | succ _ ih => exact include_old ih

theorem all_rounds (h : t+1 ≤ Variable.rank T N) (d : ℕ)
    {g : Branch.Vector} (hg : present T N t g) (hp : parity g = 1)
    {j k : Row T (N+d+1)}
    (he : responds T (h.trans (rank_mono T (Nat.le_add_right N d))) j k g) :
    rounds T e h d j k := by
  induction d with
  | zero =>
    exact round_full T e h ((columns_iff T e h j k 1).mpr ⟨g,hg,hp,he⟩) (fun _ => trivial)
  | succ d ih =>
    let ht := h.trans (rank_mono T (Nat.le_add_right N (d+1)))
    have hf := present_add T hg (d+1)
    apply round_full T e ht (p:=rounds T e h d)
      ((columns_iff T e ht j k 1).mpr ⟨g,hf,hp,he⟩)
    intro z
    apply ih
    have hw := skew_read T e ht j k hf he z.rev
    rw [hp,toggle_one,Fin.rev_rev] at hw
    exact hw

def predictable :=
  ∃ j k : ∀ n, Row T (n+1), ∀ t, ∃ N, ∃ h : t+1 ≤ Variable.rank T N,
    ∀ d, rounds T e h d (j (N+d)) (k (N+d))

theorem displaced_criterion : predictable T e ↔ HasBranch T := by
  constructor
  · rintro ⟨j,k,hr⟩
    apply (reading_criterion T e).mp
    refine ⟨id,j,k,tendsto_id,?_⟩
    intro t
    obtain ⟨N,h,hh⟩ := hr t
    refine ⟨N,?_⟩
    filter_upwards [eventually_ge_atTop N] with m hm
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨g,hN,hg,hp,he⟩ := bounded T e h d (hh d)
    let ht := h.trans (rank_mono T (Nat.le_add_right N d))
    exact ⟨ht,(test_transport T e ht _ _ N).mpr
      ⟨(actual_signed T e ht _ _ _ 1).mpr ⟨g,hg,hp,he⟩,
        (quiet_iff T e ht _ _ hg hp he N).mpr hN⟩⟩
  · intro hb
    obtain ⟨g,hl,hc,hp⟩ := (odd_iff T).mpr hb
    refine ⟨origin T,shiftedOrigin T g,?_⟩
    intro t
    obtain ⟨N,h,hg⟩ := ((eventual_rank T (t+1)).and
      ((eventual_level T t (g t)).mp (hl t))).exists
    exact ⟨N,h,fun d => all_rounds T e h d hg (hp t) (shift_responds T g hc _)⟩

end ToralAbC.Nested.Descent.Dual
