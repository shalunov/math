module
public import ManyRow14
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace EAC.ResultI.Count.HP.Geo.ManyRow14
open EAC.ResultI.Count.HP.Uniform Uniform.Trace14 Uniform.Capture14 Uniform.SurfaceSigns ManyJet14

/-- The scalar chain estimate with all lower rows retained. This is obtained
by specializing the already verified two-variable estimate to a dummy fibre. -/
theorem scalar_rows (k E A Q : ℕ) (hE : 1 ≤ E) :
    ∃ C : ℕ, ∀ (g X : ℝ → ℝ) s, ContDiffAt ℝ (k+1 : ℕ) g (X s) →
      ContDiffAt ℝ (k+1 : ℕ) X s → (∀ i, 1 ≤ i → i ≤ k+1 → |iteratedDeriv i X s| ≤ E) →
      (∀ j ≤ k, |iteratedDeriv j g (X s)| ≤ A) →
      |deriv X s * iteratedDeriv (k+1) g (X s)| ≤ Q →
      ∀ j ≤ k+1, |iteratedDeriv j (g ∘ X) s|  ≤  C := by
  obtain ⟨C,H⟩ := HorizontalChain14.row_advance k E A Q hE
  refine ⟨C,?_⟩
  intro g X s hg hx hb hl hc j hj
  let F := fun z : Space 2 => g (z 0)
  have he : HorizontalChain14.rowFn F 0 0 = g := by funext x;simp [HorizontalChain14.rowFn,F]
  have lo : ∀ a ≤ k, |Uniform.SurfaceSigns.mixed F (HorizontalChain14.word a 0) ![X s,0]|  ≤  A := by
    intro a ha
    simpa only [HorizontalChain14.word_iter,F,iteratedDeriv_zero,Matrix.cons_val_zero] using hl a ha
  have cap : |deriv X s * dx (Uniform.SurfaceSigns.mixed F (HorizontalChain14.word k 0)) (X s) 0|  ≤  Q := by
    rwa [HorizontalChain14.dx_word,he]
  have hu := H F X 0 s 0 (he ▸ hg) hx hb lo cap j hj
  simpa only [HorizontalChain14.word_horizontal,F,iteratedDeriv_zero,Matrix.cons_val_zero] using hu

theorem expand_clock (X : ℝ → ℝ) (u : Space (p+1)) :
    oneClock 0 X u = Local.put (X (u 0)) (Fin.tail u) := by
  funext i; cases i using Fin.cases with
  | zero => simp [oneClock,Local.put]
  | succ j => simp [oneClock,Local.put,Fin.tail]

theorem inside_clock {X : ℝ → ℝ} (h : ∀ t, unit t → unit (X t)) {u : Space (p+1)} (hu : cube u) :
    cube (oneClock 0 X u) := by rw [expand_clock];exact put_cube (h _ (hu 0)) (fun j => hu j.succ)

theorem smooth_clock {X : ℝ → ℝ} {m : ℕ} {u : Space (p+1)} (h : ContDiffAt ℝ m X (u 0)) :
    ContDiffAt ℝ m (oneClock 0 X) u := by
  have he : oneClock (0 : Fin (p+1)) X = (fun v => Local.put (X (v 0)) (Fin.tail v)) := funext (expand_clock X)
  rw [he]
  apply contDiffAt_pi.mpr
  intro j;cases j using Fin.cases with
  | zero =>
    change ContDiffAt ℝ m (fun z : Space (p+1) => X (z 0)) u
    exact h.comp u (contDiffAt_apply ℝ (fun _ : Fin (p+1) => ℝ) 0 u)
  | succ j => exact contDiffAt_apply ℝ (fun _ : Fin (p+1) => ℝ) j.succ u

theorem smooth_section {F : Space (p+1) → ℝ} {m k b : ℕ} (hF : HorizontalChain14.Smooth m F {u|cube u})
    {d : Index p} (hd : ∀ j,d j ≤ b) (hm : k+p*b+1 ≤ m) {u : Space (p+1)} {x : ℝ}
    (hu : cube (Function.update u 0 x)) :
    ContDiffAt ℝ (k+1:ℕ) (fun z => Uniform.SurfaceSigns.mixed F (trailing p d) (Function.update u 0 z)) x := by
  have hl := length_letters p b d hd
  have hs := HorizontalChain14.Smooth.mixed (k:=k+1) (cube_open _) (trailing p d)
    (hF.lower (by simp [trailing];omega))
  have h : ContDiffAt ℝ (k+1:ℕ) (Function.update u 0) x := by
    apply contDiffAt_pi.mpr;intro i
    by_cases e:i=0
    · subst i;simp only [Function.update_self];fun_prop
    simp only [Function.update_of_ne e];exact contDiffAt_const
  exact (hs _ hu).comp x h

end EAC.ResultI.Count.HP.Geo.ManyRow14
