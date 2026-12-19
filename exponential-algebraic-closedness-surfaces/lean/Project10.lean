module
public import Rosen10
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Path
open Local

def planeVars : Set (ℝ × ℝ → ℂ) :=
  {g | g = (fun z => (z.1:ℂ)) ∨ g = (fun z => (z.2:ℂ))}

def GraphSigns : Prop :=
  ∀ f : ℝ → ℝ, Form false planeVars (fun z => z.1 ∈ Icc (0:ℝ) 1 ∧ f z.1 = z.2) →
    AnalyticOnNhd ℝ f (Ioo (0:ℝ) 1) → Signs f

theorem plane_graph {n : ℕ} {r : ℝ → Space n} (h : intervalGraph false (vars n) r)
    (j : Fin n) :
    Form false planeVars (fun z => z.1 ∈ Icc (0:ℝ) 1 ∧ r z.1 j = z.2) := by
  let W := extra planeVars n
  let k : (ℝ × ℝ) × Point n → ℝ × Space n := fun z => (z.1.1,readV z.2)
  have hv (i : Fin n) : Expr false W (fun z => (readV z.2 i : ℂ)) :=
    Expr.re (Expr.var (f := fun z : (ℝ × ℝ) × Point n => z.2.1 i) (.inr ⟨.inl i,rfl⟩))
  have he := Form.subst_input (b' := false) (V := W) h id k (by
    rintro _ (rfl|⟨_,⟨i,rfl⟩,rfl⟩)
    · exact .var (.inl ⟨_,.inl rfl,rfl⟩)
    exact hv i)
  have hy : Expr false W (fun z => (z.1.2:ℂ)) := .var (.inl ⟨_,.inr rfl,rfl⟩)
  apply (Form.ex (he.conj (Form.eq (hv j) hy))).congr
  intro z
  constructor
  · rintro ⟨p,⟨hz,hp⟩,hy⟩
    refine ⟨hz,?_⟩
    exact (congrFun hp j).trans (Complex.ofReal_injective hy)
  rintro ⟨hz,hy⟩
  let p : Point n := (fun i => r z.1 i,0)
  have heq : r z.1 = readV p := by funext i; simp [p,readV]
  exact ⟨p,⟨hz,heq⟩,congrArg Complex.ofReal ((congrFun heq.symm j).trans hy)⟩

theorem signs_of_plane (sg : GraphSigns) : PeriodSigns := by
  intro n r hg hr j
  apply sg _ (plane_graph hg j)
  intro t ht
  exact analyticAt_pi_iff.mp (hr t ht) j
end EAC.ResultI.Count.HP.Path
end
