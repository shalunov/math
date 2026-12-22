module
public import PlotInduction14
public import FinishedSections14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Minor14
open Geo Generic14 SurfaceCount SurfaceSigns Tame14 Capture14 Trace14 Product14 AffineCuts14
variable {I : Type} {p n r : ℕ} {b : Bool}

def Smoothing (b : Bool) (p n : ℕ) := ∀ {I : Type} [Fintype I]
    {g : (I→ℝ)→Space (p+1)→Space n} {P : (I→ℝ)→ℝ→Prop}, enc b g → Test b P → ∀m B,
    (∀x t, unit t → P x t → FibreSmooth (p*(6*m+3)+1) (g x) t) →
    (∀x t, unit t → P x t → FibreBound (6*m+3) B (g x) t) →
    Away (fun x t => unit t → P x t → JointSmooth m (g x) t)

theorem close_plots [NeZero n] (un : Scalar b) (hreg : Smoothing b p n) (r : ℕ) :
    ∃ m d, Finish b p n m d r := by
  let k := ManyRow14.budget p r
  let m := max k (p*(6*k+3)+1)
  let d := max (2*r) (6*k+3)
  refine ⟨m,d,?_⟩
  intro I inst Y shots
  obtain ⟨L,B,g,a,hg,ha,hit,profiles⟩ := shots
  let S i x := sectionImage (a i x) (g i x)
  have sub (i x) : S i x ⊆ Y x := by
    rintro z ⟨t,ht,ha,v,hv,rfl⟩
    exact (profiles i x t ht ha).1 _ hv
  apply exact_join (S:=S)
  · intro i
    have cs (q : ℕ) (hq : q ≤ m) (x t) (ht : unit t) (ha : a i x t) : FibreSmooth q (g i x) t :=
      fun v hv => ((profiles i x t ht ha).2.1 v hv).of_le (by exact_mod_cast hq)
    have bd (q : ℕ) (hq : q ≤ d) (x t) (ht : unit t) (ha : a i x t) : FibreBound q B (g i x) t :=
      fun j e ee v hv => (profiles i x t ht ha).2.2 j e (fun z => (ee z).trans hq) v hv
    obtain ⟨K,H⟩ := hreg (hg i) (ha i) k B (cs _ (Nat.le_max_right _ _)) (bd _ (Nat.le_max_right _ _))
    have hj : Away (fun x t => a i x t → unit t → JointSmooth k (g i x) t) := by
      refine ⟨K,fun x => ?_⟩
      obtain ⟨s,hs,h⟩ := H x
      exact ⟨s,hs,fun t ht h₁ h₂ => h t ht h₂ h₁⟩
    exact (finish_section un r (hg i) (ha i) hj (cs _ (Nat.le_max_left _ _)) (bd _ (Nat.le_max_left _ _))).guard
      (fun x box z hz => box _ (sub i x hz))
  · exact fun x _ i => sub i x
  intro x _ z hz
  obtain ⟨i,t,v,ht,ha,hv,he⟩ := hit x z hz
  exact ⟨i,t,ht,ha,v,hv,he⟩
end EAC.ResultI.Count.HP.Uniform.Minor14
end
