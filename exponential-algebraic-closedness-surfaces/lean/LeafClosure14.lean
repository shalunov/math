module
public import LeafTables14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.FibreJoint14
open Geo SurfaceSigns ManyJet14 HorizontalChain14 ManyCapture14 Capture14
variable {p : ℕ} {I : Type} {b : Bool}
theorem row_single (f : Space (p+1) → ℝ) (j : Fin p) :
    row f (bump 0 j) = delta j.succ f := by
  have h := (letters_bump (0 : Index p) j).symm
  rw [letters_zero] at h
  have e := List.perm_singleton.mp h
  simp [row,e,SurfaceSigns.mixed]
theorem bq {k B : ℕ} {f : Space (p+1) → ℝ} {t} (h : Bounded k B f t) {a : Index p}
    (hk : ∀i,a i+1<k) {y : Space p} (hy : cube y) :
    DifferentiableAt ℝ (tab f t a) y := (table_frechet h.1 h.2 hk hy).differentiableAt
theorem bounded_leaf2 {k B : ℕ} {f : Space (p+1) → ℝ} {t : ℝ} (h : Bounded k B f t) (hk : 3≤k) :
    Leaf2 f t B := by
  let D := tab f t
  have hs : StrongCoherent 2 D := strong_of_higher h.1 (by omega)
  have first (j : Fin p) : delta j (leaf f t) = D (bump 0 j) := by
    funext y;change _ = row f _ (Local.put t y);rw [row_single,delta_leaf]
  refine ⟨fun y hy => ?_,fun j y hy => ?_,fun i j y hy => ?_⟩
  · rw [←tab_zero f t]
    exact bq h (fun i => by simp;omega) hy
  · rw [first];exact bq h (fun i => by simp [bump];split <;> omega) hy
  rw [first]
  have l (i : Fin p) : bump (0:Index p) j i ≤ 1 := by simp [bump];split <;> omega
  have e := (hs.partial (a := bump 0 j) (fun i => (l i).trans (by decide)) (j := i) (by have := l i;omega) hy).deriv
  change |deriv _ _| ≤ _
  rw [e]
  exact h.2 _ (fun q => by have := l q;change bump 0 j q + (if q=i then 1 else 0) ≤ k;split <;> omega) _ hy

theorem local_diff [Fintype I] (un : Scalar b) {f : (I→ℝ)→Space (p+1)→ℝ} (hf : SurfaceCount.SliceGraph b f) :
    Away (fun x t => unit t → LocalTable 3 (f x) t → ∀y,cube y → DifferentiableAt ℝ (f x) (Local.put t y)) := by
  obtain ⟨K,H⟩ := diff_local un hf
  refine ⟨K,fun x => ?_⟩
  obtain ⟨s,hs,S⟩ := H x
  exact ⟨s,hs,fun t ht hu ⟨B,HB⟩ => S t ht hu ⟨B,by positivity,HB.mono (fun s h => bounded_leaf2 h le_rfl)⟩⟩
theorem tail_local {k : ℕ} {f : Space (p+1) → ℝ} {t} (h : LocalTable (k+2) f t) (j : Fin p) :
    LocalTable k (delta j.succ f) t := by
  obtain ⟨B,H⟩ := h
  rw [←row_single f j]
  exact ⟨B,H.mono (fun s hh => shift_bounded hh _ (by omega) (fun i => by simp [bump];split <;> omega))⟩

/-- An actual finite exceptional set of horizontal values can be avoided on
one whole neighbourhood of each remaining value. No definability of its
chosen enumeration, or global bound on a local chart coefficient, is used. -/
theorem away_near {P : (I→ℝ)→ℝ→Prop} (h : Away P) : Away (fun x t => ∀ᶠ s in 𝓝 t,P x s) := by
  obtain ⟨K,H⟩ := h
  refine ⟨K,fun x => ?_⟩
  obtain ⟨s,hs,S⟩ := H x
  refine ⟨s,hs,fun t ht => ?_⟩
  filter_upwards [s.finite_toSet.isClosed.isOpen_compl.mem_nhds (show t∈(s:Set ℝ)ᶜ from ht)] with z hz
  exact S z hz
end EAC.ResultI.Count.HP.Uniform.FibreJoint14
end
