module
public import VerticalBuffer14
public import PulledSigns14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open EAC.ResultI.Count.HP.Uniform.Exact14 Geo Geo.VerticalPower14 SurfaceCount

/-- Vertical only; the horizontal parameter is literally unchanged. -/
def vparam (r : ℕ) (s : Option Bool) (u : Space 2) : Space 2 := ![u 0, vert r s (u 1)]

theorem vparam_inside {r : ℕ} (hr : 0 < r) (s : Option Bool) {u : Space 2} (hu : twice u) :
    twice (vparam r s u) := by
  intro j; fin_cases j
  · exact hu 0
  have h := vert_inside hr s (hu 1)
  exact ⟨h.1,h.2.trans (by norm_num)⟩

theorem vparam_cover {r : ℕ} (hr : 0 < r) {u : Space 2} (hu : cube u) :
    ∃ s v, cube v ∧ vparam r s v = u := by
  obtain ⟨s,t,ht,et⟩ := vert_cover hr (hu 1)
  refine ⟨s,![u 0,t],?_,?_⟩
  · intro j; fin_cases j
    · exact hu 0
    exact ht
  funext j; fin_cases j
  · rfl
  exact et

def verticalCharts {n : ℕ} (r : ℕ) (W : Set (Space 2 → Space n)) :=
  {g | ∃ f ∈ W, ∃ s, g = f ∘ vparam r s}

/-- No new real slots are needed to apply the vertical power buffer. -/
def Bank.vertical {b n} (D : Bank b 2 n) (r : ℕ) (s : Option Bool) : Bank b 2 n where
  Param := D.Param
  finite := D.finite
  eval := fun q => D.eval q ∘ vparam r s
  form := by
    intro j α U x u y hx hu hy
    apply D.form j hx _ hy
    intro k; fin_cases k
    · exact hu 0
    exact pow_term (Ruled.add_term (c (halfOffset s)) (Ruled.mul_term (c (halfSlope s)) (hu 1))) r

theorem vertical_catalogue {b : Bool} {n r : ℕ} {W : Set (Space 2 → Space n)} (h : Catalogue b W) :
    Catalogue b (verticalCharts r W) := by
  classical
  obtain ⟨N,D,hD⟩ := h
  let J := Fin N × Option Bool
  let e := Fintype.equivFin J
  refine ⟨_,fun i => (D (e.symm i).1).vertical r (e.symm i).2,?_⟩
  rintro g ⟨f,hf,s,rfl⟩
  obtain ⟨i,q,hq⟩ := hD _ hf
  refine ⟨e (i,s),?_⟩
  have he (w : J) (hw : w = (i,s)) : ∃ p, ((D w.1).vertical r w.2).eval p = f ∘ vparam r s := by
    cases hw
    exact ⟨q,congrArg (fun a => a ∘ vparam r s) hq⟩
  exact he _ (e.symm_apply_apply _)

/-- Keep the genuine iterated binary-coordinate derivative language used by
the sign and capture gates, on arbitrary points of the doubled square. -/
theorem vertical_mixed_buffer {r C : ℕ} {f : Space 2 → ℝ}
    (h : ∀ x ∈ Ioo (0:ℝ) 2, ∀ j ≤ r, ∀ t ∈ Ioo (0:ℝ) 1,
      |iteratedDeriv j (fun z => f ![x,z^r]) t| ≤ C)
    (s : Option Bool) {u : Space 2} (hu : twice u) {k : ℕ} (hk : k ≤ r) :
    |SurfaceSigns.mixed (f ∘ vparam r s) (List.replicate k 1) u| ≤ C := by
  have eu : u = ![u 0,u 1] := by funext j; fin_cases j <;> rfl
  calc
    _ = |iteratedDeriv k (fun z => f ![u 0,vert r s z]) (u 1)| := by
      conv_lhs => rw [eu,vertical_iter]
      rfl
    _ ≤ C := restore (H := fun x t => f ![x,t]) (C := C) h s _ (hu 0) k hk _ (hu 1)

end EAC.ResultI.Count.HP.Uniform.Trace14
