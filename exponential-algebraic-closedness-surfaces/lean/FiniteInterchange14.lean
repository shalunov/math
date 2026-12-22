module
public import HorizontalRow14
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace EAC.ResultI.Count.HP.Geo.HorizontalChain14
open Uniform.SurfaceSigns
variable {n : ℕ} {D : Set (Space n)} {F : Space n → ℝ}

/-- Finite-order smoothness on the domain where equality of local charts holds. -/
def Smooth (k : ℕ) (F : Space n → ℝ) (D : Set (Space n)) := ∀ z ∈ D, ContDiffAt ℝ k F z

theorem Smooth.lower {k l : ℕ} (h : Smooth k F D) (hl : l ≤ k) : Smooth l F D :=
  fun z hz => (h z hz).of_le (by exact_mod_cast hl)

theorem delta_eq_on (hD : IsOpen D) (h : Smooth 1 F D) {z : Space n} (hz : z ∈ D) (i : Fin n) :
    Uniform.SurfaceSigns.delta i F =ᶠ[𝓝 z] fun x => fderiv ℝ F x (axis i) := by
  filter_upwards [hD.mem_nhds hz] with v hv
  exact delta_eq_part ((h v hv).differentiableAt (by simp)) i

theorem Smooth.delta {k : ℕ} (hD : IsOpen D) (h : Smooth (k+1) F D) (i : Fin n) :
    Smooth k (Uniform.SurfaceSigns.delta i F) D := by
  intro z hz
  have hd : ContDiffAt ℝ k (fderiv ℝ F) z :=
    (h z hz).fderiv_right (by exact_mod_cast (show k+1 ≤ k+1 by omega))
  have h' := hd.clm_apply (contDiffAt_const (c := axis i))
  exact h'.congr_of_eventuallyEq (delta_eq_on hD (h.lower (by omega)) hz i)

theorem Smooth.mixed {k : ℕ} (hD : IsOpen D) (w : List (Fin n))
    (h : Smooth (w.length+k) F D) : Smooth k (Uniform.SurfaceSigns.mixed F w) D := by
  induction w generalizing k with
  | nil => simpa only [Uniform.SurfaceSigns.mixed,List.length_nil,Nat.zero_add] using h
  | cons i w ih =>
    apply Smooth.delta hD _ i
    apply ih (k:=k+1)
    exact h.lower (by simp; omega)

theorem two_delta (hD : IsOpen D) (h : Smooth 2 F D) {z : Space n} (hz : z ∈ D) (i j : Fin n) :
    Uniform.SurfaceSigns.delta i (Uniform.SurfaceSigns.delta j F) z =
      fderiv ℝ (fderiv ℝ F) z (axis i) (axis j) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    ((h z hz).fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have d1 := ((h.delta hD j) z hz).differentiableAt (by simp)
  rw [delta_eq_part d1]
  unfold Uniform.SurfaceSigns.part
  rw [(delta_eq_on hD (h.lower (by omega)) hz j).fderiv_eq,
    fderiv_clm_apply hd (differentiableAt_const (axis j))]
  simp

theorem swap_delta (hD : IsOpen D) (h : Smooth 2 F D) {z : Space n} (hz : z ∈ D) (i j : Fin n) :
    Uniform.SurfaceSigns.delta i (Uniform.SurfaceSigns.delta j F) z =
      Uniform.SurfaceSigns.delta j (Uniform.SurfaceSigns.delta i F) z := by
  rw [two_delta hD h hz,two_delta hD h hz]
  exact (h z hz).isSymmSndFDerivAt (by simp) _ _

theorem delta_congr_on {G : Space n → ℝ} (hD : IsOpen D) (e : EqOn F G D) {z : Space n}
    (hz : z ∈ D) (i : Fin n) : Uniform.SurfaceSigns.delta i F z = Uniform.SurfaceSigns.delta i G z := by
  apply Filter.EventuallyEq.deriv_eq
  have h0 : Function.update z i (z i) = z := Function.update_eq_self _ _
  have ht := (update_deriv z i (z i)).continuousAt
  have hu : Function.update z i (z i) ∈ D := h0.symm ▸ hz
  filter_upwards [ht (hD.mem_nhds hu)] with x hx
  exact e hx

/-- Commute one vertical derivative through all horizontal factors, with only
finite smoothness on an open domain (not globally analytic or C-infinity). -/
theorem move_vertical {D : Set (Space 2)} {F : Space 2 → ℝ} (hD : IsOpen D) (a b : ℕ)
    (h : Smooth (a+b+1) F D) :
    EqOn (Uniform.SurfaceSigns.delta 1 (Uniform.SurfaceSigns.mixed F (word a b)))
      (Uniform.SurfaceSigns.mixed F (word a (b+1))) D := by
  induction a with
  | zero => intro z _; rfl
  | succ a ih =>
    intro z hz
    have hs : Smooth 2 (Uniform.SurfaceSigns.mixed F (word a b)) D :=
      Smooth.mixed hD _ (h.lower (by simp [word] <;> omega))
    change Uniform.SurfaceSigns.delta 1 (Uniform.SurfaceSigns.delta 0 (Uniform.SurfaceSigns.mixed F (word a b))) z =
      Uniform.SurfaceSigns.delta 0 (Uniform.SurfaceSigns.mixed F (word a (b+1))) z
    rw [swap_delta hD hs hz]
    exact delta_congr_on hD (ih (h.lower (by omega))) hz 0

end EAC.ResultI.Count.HP.Geo.HorizontalChain14
