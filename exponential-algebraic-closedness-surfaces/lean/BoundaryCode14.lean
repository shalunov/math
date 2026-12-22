module
public import FullWitness14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open Path.RealSigns EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns Geo Uniform.Capture14
variable {S I : Type} {n : ℕ}
/-- Two signed endpoint flags and two endpoint values; the encoding also
represents both unbounded rays, the entire real line, and the empty set. -/
def bandCode (d : Fin 4→ℝ) (t : ℝ) :=
  (d 0 < 0 ∨ (d 0=0 ∧ ¬ t<d 1) ∨ (0<d 0 ∧ d 1<t)) ∧
  (d 2 < 0 ∨ (d 2=0 ∧ ¬ d 3<t) ∨ (0<d 2 ∧ t<d 3))
theorem bandCode_form {α:Type} {U:Set (α→ℂ)} {b:Bool} {d:α→Fin 4→ℝ} {t:α→ℝ}
    (hd : V b U d) (ht : T b U t) : Form b U (fun a=>bandCode (d a) (t a)) :=
  (Uniform.either (Uniform.lt (hd 0) (Uniform.c 0)) (Uniform.either ((Uniform.eq (hd 0) (Uniform.c 0)).conj (Uniform.lt ht (hd 1)).neg)
    ((Uniform.lt (Uniform.c 0) (hd 0)).conj (Uniform.lt (hd 1) ht)))).conj
  (Uniform.either (Uniform.lt (hd 2) (Uniform.c 0)) (Uniform.either ((Uniform.eq (hd 2) (Uniform.c 0)).conj (Uniform.lt (hd 3) ht).neg)
    ((Uniform.lt (Uniform.c 0) (hd 2)).conj (Uniform.lt ht (hd 3)))))
theorem bandCode_exists {D : Set ℝ} (h : IsPreconnected D) : ∃ d,∀t,t∈D↔bandCode d t := by
  obtain H := h.mem_intervals
  simp only [mem_insert_iff,mem_singleton_iff] at H
  rcases H with H|H|H|H|H|H|H|H|H|H
  · refine ⟨![0,sInf D,0,sSup D],fun t=>?_⟩
    conv_lhs => rw [H]
    norm_num [bandCode]
  · refine ⟨![0,sInf D,1,sSup D],fun t=>?_⟩
    conv_lhs => rw [H]
    norm_num [bandCode]
  · refine ⟨![1,sInf D,0,sSup D],fun t=>?_⟩
    conv_lhs => rw [H]
    norm_num [bandCode]
  · refine ⟨![1,sInf D,1,sSup D],fun t=>?_⟩
    conv_lhs => rw [H]
    norm_num [bandCode]
  · refine ⟨![0,sInf D,-1,0],fun t=>?_⟩
    conv_lhs => rw [H]
    norm_num [bandCode]
  · refine ⟨![1,sInf D,-1,0],fun t=>?_⟩
    conv_lhs => rw [H]
    norm_num [bandCode]
  · refine ⟨![-1,0,0,sSup D],fun t=>?_⟩
    conv_lhs => rw [H]
    norm_num [bandCode]
  · refine ⟨![-1,0,1,sSup D],fun t=>?_⟩
    conv_lhs => rw [H]
    norm_num [bandCode]
  · refine ⟨![-1,0,-1,0],fun t=>?_⟩
    conv_lhs => rw [H]
    norm_num [bandCode] <;> grind
  · refine ⟨![0,1,0,0],fun t=>?_⟩
    conv_lhs => rw [H]
    norm_num [bandCode] <;> grind
/-- After arbitrary (not necessarily definable) choice of real parameters,
a uniformly finite-boundary unary family has a single semialgebraic code. -/
theorem boundary_code {P : S×ℝ→Prop} (h : BoundaryFinite P) :
    ∃k:ℕ,∃d:S→Fin k×Fin 4→ℝ,∀x t, P (x,t) ↔ ∃j,bandCode (fun i=>d x (j,i)) t := by
  classical
  obtain ⟨k,H⟩ := boundary_cells h
  choose D conn sets using H
  choose d hd using fun x j=>bandCode_exists (conn x j)
  refine ⟨k,fun x z=>d x z.1 z.2,fun x t=>?_⟩
  change t∈{u|P (x,u)} ↔ _
  rw [sets x,mem_iUnion];exact exists_congr (fun j=>hd x j t)
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
