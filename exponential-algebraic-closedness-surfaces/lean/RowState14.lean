module
public import StrongFromRows14
public import PreparedClocks14
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace EAC.ResultI.Count.HP.Geo.HorizontalChain14
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns Uniform.Trace14 Uniform.Capture14

def RowState (m k b B : ℕ) (G : Space 2 → Space 3) :=
  (∀ u, cube u → ContDiffAt ℝ m G u) ∧
    ∀ (j : Fin 3) a, a ≤ k → ∀ l, l ≤ b → ∀ u, cube u →
      |Uniform.SurfaceSigns.mixed (fun z => G z j) (word a l) u| ≤ B

def Refines (M : Set (Space 2 → Space 3)) (m k b K C : ℕ) (G : Space 2 → Space 3) :=
  ∃ L : Fin K → Space 2 → Space 3, ∀ u, cube u → ∃ i, L i ∈ M ∧
    RowState m k b C (L i) ∧ (∀ z, cube z → ∃ p, cube p ∧ L i z = G p) ∧
    ∃ v, cube v ∧ L i v = G u

theorem pair_cube {x t : ℝ} (hx : unit x) (ht : unit t) : cube (![x,t] : Space 2) := by
  intro j;fin_cases j
  · exact hx
  exact ht

theorem vec_eq (u : Space 2) : (![u 0,u 1] : Space 2) = u := by
  funext i;fin_cases i <;> rfl

def probe (D : Bank false 2 3) (k b : ℕ) (a : Fin 3 × Fin (b+1))
    (p : D.Param → ℝ) := Uniform.SurfaceSigns.mixed (fun z => D.eval p z a.1) (word k a.2.val)

theorem probe_form (D : Bank false 2 3) (k b : ℕ) (a : Fin 3 × Fin (b+1)) :
    SliceGraph false (probe D k b a) :=
  mixedForm (f := fun p u => D.eval p u a.1) (D.form a.1) (word k a.2.val)

theorem coord_smooth {m : ℕ} {G : Space 2 → Space 3} (hs : ∀ u, cube u → ContDiffAt ℝ m G u) (j : Fin 3) :
    Smooth m (fun z => G z j) {u | cube u} := fun z hz => contDiffAt_pi.mp (hs z hz) j

theorem probe_clocks (D : Bank false 2 3) (m k b B : ℕ) (hm : k+b+1 ≤ m) :
    ∃ W : Set (Space 1 → Space 1), Catalogue false W ∧ ∃ K C, ∀ p,
      RowState m k (b+1) B (D.eval p) → SmoothProbes W m K C (fun i => probe D k b i p) := by
  letI := D.finite
  let good := fun p => RowState m k (b+1) B (D.eval p)
  apply uniform_clocks_if good (probe_form D k b) B B m
  · intro i p hp x y hx hy
    have hi := i.2.isLt
    exact hp.2 i.1 k le_rfl i.2.val (by omega) _ (pair_cube hx hy)
  · intro i p hp x y hx hy
    have hi := i.2.isLt
    have h := (coord_smooth hp.1 i.1).lower (l:=(word k i.2.val).length+1) (by simp [word];omega)
    exact ((Smooth.mixed (cube_open 2) _ h) _ (pair_cube hx hy)).differentiableAt (by simp)
  intro i p hp x y hx hy
  have hi := i.2.isLt
  have he := move_vertical (cube_open 2) k i.2.val ((coord_smooth hp.1 i.1).lower (by omega)) (pair_cube hx hy)
  exact (show |dy (probe D k b i p) x y| = _ from congrArg abs he).le.trans
    (hp.2 i.1 k le_rfl _ (by omega) _ (pair_cube hx hy))

theorem smooth_rowFn {m b k : ℕ} {F : Space 2 → ℝ} (hs : Smooth m F {u | cube u})
    (hm : b+k ≤ m) {x t : ℝ} (hx : unit x) (ht : unit t) :
    ContDiffAt ℝ k (rowFn F b t) x := by
  have hS := Smooth.mixed (k:=k) (cube_open 2) (word 0 b)
    (hs.lower (by simpa [word] using hm))
  have hT : ContDiffAt ℝ k (fun z : ℝ => (![z,t] : Space 2)) x := by
    apply contDiffAt_pi.mpr
    intro i;fin_cases i
    · exact contDiffAt_id
    exact contDiffAt_const
  have he : rowFn F b t = (Uniform.SurfaceSigns.mixed F (word 0 b)) ∘ (fun z => ![z,t]) := by
    funext z; simp only [Function.comp_apply,word_iter,iteratedDeriv_zero];rfl
  rw [he]
  exact (hS _ (pair_cube hx ht)).comp x hT

theorem horizontal_smooth {X : ℝ → ℝ} {m : ℕ} {u : Space 2} (hx : ContDiffAt ℝ m X (u 0)) :
    ContDiffAt ℝ m (horizontal X) u := by
  apply contDiffAt_pi.mpr
  intro i;fin_cases i
  · change ContDiffAt ℝ m (fun z : Space 2 => X (z 0)) u
    exact hx.comp u (contDiffAt_apply ℝ (fun _ : Fin 2 => ℝ) 0 u)
  change ContDiffAt ℝ m (fun z : Space 2 => z 1) u
  exact contDiffAt_apply ℝ (fun _ : Fin 2 => ℝ) 1 u

end EAC.ResultI.Count.HP.Geo.HorizontalChain14
