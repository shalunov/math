import Lipecki.Obstruction

/-! The simultaneous operator from a continuous section. Extremality
is stated in each fibre over the given positive charge. -/
open Set Filter Topology
noncomputable section
namespace Lipecki
open MeasureTheory TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {q : C(Y,X)} {s : C(X,Y)} {μ : Charge X} {ν τ σ : Charge Y} {x : X}

def ExtremeLift (q : C(Y,X)) (μ : Charge X) (ν : Charge Y) :=
  IsLift q μ ν ∧ ∀ (a : ℝ), 0 < a → a < 1 → ∀ τ σ : Charge Y,
    IsLift q μ τ → IsLift q μ σ → ν = a • τ + (1-a) • σ → τ = ν ∧ σ = ν

def transpose (P : C(Y,ℝ) →L[ℝ] C(X,ℝ)) : Charge X →L[ℝ] Charge Y where
  toFun ρ := StrongDual.toWeakDual ((WeakDual.toStrongDual ρ).comp P)
  map_add' _ _ := by apply charge_ext;intro f;rfl
  map_smul' _ _ := by apply charge_ext;intro f;rfl
  cont := WeakDual.continuous_of_continuous_eval fun f => WeakDual.eval_continuous (P f)

def push (s : C(X,Y)) : Charge X →L[ℝ] Charge Y :=
  transpose (ContinuousMap.compCLM ℝ ℝ s)

@[simp] theorem push_apply (s : C(X,Y)) (μ : Charge X) (f : C(Y,ℝ)) :
    push s μ f = μ (f.comp s) := rfl

theorem push_lift (r : Function.RightInverse s q) (h : Positive μ) :
    IsLift q μ (push s μ) := by
  refine ⟨fun f t => h _ (fun z => t (s z)),fun f => ?_⟩
  rw [push_apply]
  exact congrArg μ (show (f.comp q).comp s = f by ext z; simp [r z])

def distanceTest (f g : C(Y,ℝ)) : C(Y,ℝ) :=
  ⟨fun z => |f z - g z|, (f.continuous.sub g.continuous).abs⟩

theorem Positive.equal_of_bound (v : Positive ν) {f g H : C(Y,ℝ)}
    (a : ∀ y, |f y - g y| ≤ H y) (b : ν H = 0) : ν f = ν g := by
  have h := v.mono (f:=f-g) (g:=H) (fun y => le_of_abs_le (a y))
  have k := v.mono (f:=g-f) (g:=H) (fun y => le_of_abs_le ((abs_sub_comm _ _).le.trans (a y)))
  rw [map_sub,b] at h k
  exact le_antisymm (sub_nonpos.mp h) (sub_nonpos.mp k)

theorem zero_parts {a : ℝ} (h : 0 < a) (k : a < 1) (w : Positive τ) (v : Positive σ)
    (l : ν = a • τ + (1-a) • σ) {f : C(Y,ℝ)} (b : ∀ z, 0 ≤ f z) (e : ν f = 0) :
    τ f = 0 ∧ σ f = 0 := by
  rw [l] at e
  change a * τ f + (1-a) * σ f = 0 at e
  have p := w f b
  have t := v f b
  have g := sub_pos.mpr k
  exact ⟨p.eq_or_lt.resolve_right (fun j =>
    (add_pos_of_pos_of_nonneg (mul_pos h j) (mul_nonneg g.le t)).ne' e) |>.symm,
    t.eq_or_lt.resolve_right (fun j =>
    (add_pos_of_nonneg_of_pos (mul_nonneg h.le p) (mul_pos g j)).ne' e) |>.symm⟩

theorem push_extreme (r : Function.RightInverse s q) (h : Positive μ) :
    ExtremeLift q μ (push s μ) := by
  refine ⟨push_lift r h,?_⟩
  intro a a₀ a₁ τ σ t b e
  have zero (f : C(Y,ℝ)) :=
    zero_parts a₀ a₁ t.1 b.1 e (f:=distanceTest f ((f.comp s).comp q))
      (fun _ => abs_nonneg _) (by
        rw [push_apply]
        have z : (distanceTest f ((f.comp s).comp q)).comp s = 0 := by
          ext x
          change |f (s x) - f (s (q (s x)))| = 0
          rw [r x,sub_self,abs_zero]
        rw [z,map_zero])
  refine ⟨charge_ext fun f => ?_,charge_ext fun f => ?_⟩
  · exact (t.1.equal_of_bound (g:=(f.comp s).comp q) (fun _ => le_rfl) (zero f).1).trans
      (t.2 (f.comp s))
  exact (b.1.equal_of_bound (g:=(f.comp s).comp q) (fun _ => le_rfl) (zero f).2).trans
    (b.2 (f.comp s))

theorem base_event (r : Function.RightInverse s q) (μ : Charge X) (U : Clopens Y) :
    ∃ V : Clopens X, push s μ (distanceTest (flag U) ((flag V).comp q)) = 0 := by
  let V : Clopens X := ⟨s ⁻¹' (U : Set Y),U.isClopen.preimage s.continuous⟩
  refine ⟨V,?_⟩
  have e : (distanceTest (flag U) ((flag V).comp q)).comp s = 0 := by
    ext z
    change |flag U (s z) - flag V (q (s z))| = 0
    rw [r z]
    have h : flag U (s z) = flag V z := by
      by_cases g : s z ∈ U
      · rw [flag_one g,flag_one (U:=V) g]
      rw [flag_zero g,flag_zero (U:=V) g]
    rw [h,sub_self,abs_zero]
  rw [push_apply,e,map_zero]

end Lipecki
