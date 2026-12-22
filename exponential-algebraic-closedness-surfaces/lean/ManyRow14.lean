module
public import ManyClock14
public import VectorSmoothClock14
public import VectorIteration14
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace EAC.ResultI.Count.HP.Geo.ManyRow14
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns Uniform.Trace14 Uniform.Capture14
open ManyJet14
open HorizontalChain14 (Smooth)
def trailing (p : ℕ) (d : Index p) : List (Fin (p+1)) := (ManyJet14.letters p d).map Fin.succ
def W (a : ℕ) (d : Index p) : List (Fin (p+1)) := List.replicate a 0 ++ trailing p d

theorem len_bound {d : Index p} (h : ∀j,d j≤b) (a : ℕ) : (W a d).length ≤ a+p*b := by
  simpa [W,trailing] using Nat.add_le_add_left (length_letters p b d h) a

theorem tail_only {d : Index p} : (0 : Fin (p+1)) ∉ trailing p d := by simp [trailing]

theorem tail_bump (a : ℕ) (d : Index p) (j : Fin p) :
    (j.succ:: W a d).Perm (W a (bump d j)) := by
  have he : bump (Fin.cons a d) j.succ = Fin.cons a (bump d j) := by
    funext i;cases i using Fin.cases with
    | zero => simp [bump,Ne.symm (Fin.succ_ne_zero j)]
    | succ i => simp [bump]
  have H := letters_bump (Fin.cons a d) j.succ
  rw [he] at H
  simpa [letters,W,trailing] using H

def State (m k b B : ℕ) (G : Space (p+1) → Space n) :=
  (∀z,cube z → ContDiffAt ℝ m G z) ∧ ∀j a,a≤k → ∀d : Index p,(∀i,d i ≤ b) → ∀z,cube z →
    |Uniform.SurfaceSigns.mixed (fun u => G u j) (W a d) z| ≤ B

theorem scalar_smooth {m : ℕ} {G : Space (p+1) → Space n} (h : ∀z,cube z → ContDiffAt ℝ m G z) (j : Fin n) :
    Smooth m (fun z => G z j) {z|cube z} := fun z hz => contDiffAt_pi.mp (h z hz) j

def probe (D : Bank flag (p+1) n) (k b : ℕ) (j : Fin n × (Fin p → Fin (b+1))) (q : D.Param → ℝ) :=
  Uniform.SurfaceSigns.mixed (fun z => D.eval q z j.1) (W k (fun i => (j.2 i).val))

theorem probe_form (D : Bank flag (p+1) n) (k b : ℕ) (j : Fin n × (Fin p → Fin (b+1))) :
    SliceGraph flag (probe D k b j) :=
  mixedForm (f:=fun q z => D.eval q z j.1) (D.form j.1) _

theorem put_cube {s : ℝ} {v : Space p} (hs : unit s) (hv : cube v) : cube (Local.put s v) := by
  intro j;cases j using Fin.cases with | zero => exact hs | succ i => exact hv i

theorem probes [NeZero n] (un : Scalar flag) (D : Bank flag (p+1) n) (m k b B : ℕ) (hm : k+p*b+1≤m) :
    ∃ V : Set (Space 1 → Space 1), Catalogue flag V ∧ ∃ K C, ∀ q,
      State m k (b+1) B (D.eval q) → ManyCapture14.SmoothClocks V m K C (fun j => probe D k b j q) := by
  let _ := D.finite
  let good := fun q => State m k (b+1) B (D.eval q)
  apply ManyCapture14.uniform_clocks un good (probe_form D k b) B B m
  · intro j q hg t y ht hy
    exact hg.2 j.1 k le_rfl _ (fun i => by have := (j.2 i).isLt;omega) _ (put_cube ht hy)
  · intro j q hg z hz
    let d : Index p := fun i => (j.2 i).val
    have dd (i) : d i ≤ b := Nat.le_of_lt_succ (j.2 i).isLt
    have hl := len_bound dd k
    have S := (scalar_smooth hg.1 j.1).lower (l := (W k d).length+1) (by omega)
    exact ((Smooth.mixed (cube_open _) _ S) z hz).differentiableAt (by simp)
  intro j q hg z hz i
  let d : Index p := fun i => (j.2 i).val
  have dd (i) : d i ≤ b := Nat.le_of_lt_succ (j.2 i).isLt
  have hl := len_bound dd k
  have eq := mixed_perm (cube_open _) (tail_bump k d i) ((scalar_smooth hg.1 j.1).lower (by simp;omega)) hz
  apply (congrArg abs eq).le.trans
  exact hg.2 j.1 k le_rfl _ (fun l => by unfold bump;split <;> have := dd l <;> omega) z hz

end EAC.ResultI.Count.HP.Geo.ManyRow14
