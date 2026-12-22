module
public import ManyJet14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Geo.ManyJet14
open HorizontalChain14 Uniform.SurfaceSigns
/-- Reparametrize one chosen source coordinate without changing any other. -/
def oneClock (i : Fin p) (X : ℝ → ℝ) (u : Space p) :=
  Function.update u i (X (u i))

theorem other_update {i j : Fin p} (hij : i ≠ j) (X : ℝ → ℝ) (u : Space p) (t : ℝ) :
    oneClock i X (Function.update u j t) = Function.update (oneClock i X u) j t := by
  unfold oneClock
  rw [Function.update_of_ne hij,Function.update_comm hij.symm]

theorem self_update (i : Fin p) (X : ℝ → ℝ) (u : Space p) (t : ℝ) :
    oneClock i X (Function.update u i t) = Function.update u i (X t) := by simp [oneClock]

/-- Any transverse sequence, in any order, pulls through a one-coordinate
clock with no derivatives of the clock. This identity is total. -/
theorem transverse (F : Space p → ℝ) (i : Fin p) (X : ℝ → ℝ) (w : List (Fin p)) (hi : i ∉ w) :
    Uniform.SurfaceSigns.mixed (F ∘ oneClock i X) w =
      (Uniform.SurfaceSigns.mixed F w) ∘ oneClock i X := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    have hn : i ≠ j ∧ i ∉ w := by simpa only [List.mem_cons,not_or] using hi
    funext u
    have hj : oneClock i X u j = u j := Function.update_of_ne hn.1.symm _ _
    simp only [Uniform.SurfaceSigns.mixed,ih hn.2,Uniform.SurfaceSigns.delta,
      Function.comp_apply,other_update hn.1,hj]

/-- Fixed horizontal repetitions are exactly one-dimensional iterated
derivatives along the same base line, regardless of the other dimensions. -/
theorem repeated (F : Space p → ℝ) (i : Fin p) (a : ℕ) (w : List (Fin p)) (u : Space p) :
    Uniform.SurfaceSigns.mixed F (List.replicate a i ++ w) u =
      iteratedDeriv a (fun z => Uniform.SurfaceSigns.mixed F w (Function.update u i z)) (u i) := by
  induction a generalizing u with
  | zero => simp
  | succ a ih =>
    simp only [List.replicate_succ,List.cons_append,Uniform.SurfaceSigns.mixed,Uniform.SurfaceSigns.delta,ih,
      Function.update_idem,Function.update_self,iteratedDeriv_succ]

theorem repeated_clock (F : Space p → ℝ) (i : Fin p) (X : ℝ → ℝ) (a : ℕ)
    (w : List (Fin p)) (hi : i ∉ w) (u : Space p) :
    Uniform.SurfaceSigns.mixed (F ∘ oneClock i X) (List.replicate a i ++ w) u =
      iteratedDeriv a ((fun z => Uniform.SurfaceSigns.mixed F w (Function.update u i z)) ∘ X) (u i) := by
  rw [repeated,transverse F i X w hi]
  simp only [Function.comp_def,self_update]

/-- The horizontal speed capture gains genuine order a+1 in any source
dimension and for an arbitrary transverse word, including words mixing
several of the other variables. -/
theorem gain {F : Space p → ℝ} {i : Fin p} {X : ℝ → ℝ} {a : ℕ}
    {w : List (Fin p)} (hi : i ∉ w) (u : Space p) {E A Q : ℝ}
    (hf : ContDiffAt ℝ (a+1 : ℕ) (fun z => Uniform.SurfaceSigns.mixed F w (Function.update u i z)) (X (u i)))
    (hx : ContDiffAt ℝ (a+1 : ℕ) X (u i)) (he : 1 ≤ E) (ha : 0 ≤ A) (hq : 0 ≤ Q)
    (hb : ∀ j, 1 ≤ j → j ≤ a+1 → |iteratedDeriv j X (u i)| ≤ E)
    (hl : ∀ j ≤ a, |Uniform.SurfaceSigns.mixed F (List.replicate j i ++ w) (oneClock i X u)| ≤ A)
    (hc : |deriv X (u i) * Uniform.SurfaceSigns.delta i
      (Uniform.SurfaceSigns.mixed F (List.replicate a i ++ w)) (oneClock i X u)| ≤ Q) :
    |Uniform.SurfaceSigns.mixed (F ∘ oneClock i X) (List.replicate (a+1) i ++ w) u| ≤
      (Fintype.card (OrderedFinpartition (a+1)) : ℝ)*(E^(a+1)*(A+Q)) := by
  rw [repeated_clock F i X _ w hi]
  apply captured_chain hf hx he ha hq hb
  · intro j hj
    simpa only [repeated,oneClock,Function.update_self,Function.update_idem] using hl j hj
  have ee : Uniform.SurfaceSigns.delta i (Uniform.SurfaceSigns.mixed F (List.replicate a i ++ w)) =
      Uniform.SurfaceSigns.mixed F (List.replicate (a+1) i ++ w) := rfl
  simpa only [ee,repeated,oneClock,Function.update_self,Function.update_idem] using hc

end EAC.ResultI.Count.HP.Geo.ManyJet14
