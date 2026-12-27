import IU881SectionNull
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}
variable {Φ : N M → Real M → M.obj}
variable {s₁ s₂ s₃ s₄ δ ε : SR M} {Ψ : N M → Real M → M.obj}
variable {J K L₁ L₂ : N M → SR M}
variable {r₁ r₂ : SR M}
variable {Z₁ Z₂ : N M → Real M → M.obj}
variable {R₁ : N M → N M → Real M → M.obj}

theorem probability_null_pair (g : BorelProbability M μ)
    (u : M.mem E (ActualBorel M)) (v : M.mem X (ActualBorel M))
    (e : IU823FO.read M μ E = M.empty) (x : IU823FO.read M μ X = M.empty) :
    IU823FO.read M μ (TapeUnion M E X) = M.empty := by
  have w := borel_diff_two v u
  have t := no_mass g v w (fun _ a => ((clopenDiff_spec _ _ _).mp a).1) x
  have y : TapeUnion M E X = TapeUnion M E (ClopenDiff M X E) := by
    apply M.ext
    intro a
    rw [tapeUnion_spec,tapeUnion_spec,clopenDiff_spec]
    tauto
  rw [y,probability_add_two g u w (fun _ b => ((clopenDiff_spec _ _ _).mp b.2).2 b.1),
    e,t,cut_add_zero (numerical_zero M)]

theorem zero_complement (g : BorelProbability M μ) (b : M.mem X (ActualBorel M))
    (h : IU823FO.read M μ X = M.empty) : IU823FO.read M μ (ClopenDiff M (IU882.C M) X) = CutOne M := by
  have r := probability_complement_sum g b
  have a := g.1.2 _ ((actualBorel_sigma M).2.2.1 _ b)
  rwa [h,cutAdd_comm (numerical_zero M) a,cut_add_zero a] at r

theorem full_complement (g : BorelProbability M μ) (b : M.mem X (ActualBorel M))
    (h : IU823FO.read M μ X = CutOne M) : IU823FO.read M μ (ClopenDiff M (IU882.C M) X) = M.empty := by
  have r := probability_complement_sum g b
  have v (s) (t : M.mem s (ActualBorel M)) : inUnit M (IU823FO.read M μ s) :=
    ⟨g.1.2 _ t,probability_cut_bounded g t⟩
  have e := (actualBorel_sigma M).2.2.1 _ b
  have z := cv_add (v _ b) (v _ e)
  rw [r,h,cv_one] at z
  apply (mass_zero g e).mp
  unfold amount; grind only

theorem pick_outside (g : BorelProbability M μ) (b : M.mem X (ActualBorel M))
    (h : IU823FO.read M μ X = M.empty) : ∃ y : Real M, ¬ M.mem y.v X := by
  by_contra p
  have e : M.sub (IU882.C M) X := by
    intro v a
    obtain ⟨x,rfl⟩ := (IU882.C_spec v).mp a
    exact byContradiction (fun f => p ⟨x,f⟩)
  have r := (mass_zero g (actualBorel_sigma M).2.1).mpr (no_mass g b (actualBorel_sigma M).2.1 e h)
  rw [amount,g.2.2.1,cv_one] at r
  exact one_ne_zero r

def leaks (E X : M.obj) (y : Real M) := M.mem y.v E ∧ kernelSection d X y ≠ M.empty

theorem leaksV (e : V A f) (x : V A g) (w : RV A y) : D A (fun a => leaks d (f a) (g a) (y a)) :=
  (w.v.mem e).and ((((V.const (kernelGraph d)).rd w.v).rd x).eq (V.const _)).neg

theorem section_zero (ad : AD M) (p : M.mem E (ActualBorel M)) (u : M.mem X (ActualBorel M))
    (w : IU823FO.read M d.μ (TapeMeet M X (obsPull M d.G d.B E)) = M.empty) :
    zeroEvent M (observedMass d) (leaks d E X) := by
  have r := section_unit d (kernel_at_data d ad) u
  let P := fun i y => M.mem (Real.v y) E ∧ M.sub (mesh i) (kernelSection d X y)
  have a : tapeSequence M P := fun i v =>
    (v.v.mem (V.const E)).and (dsub (meshCode i) (r.r.code v))
  have g : leaks d E X = fun y => ∃ i : N M, P i y := by
    funext y
    apply propext
    constructor
    · rintro ⟨v,e⟩
      obtain ⟨i,j⟩ := tiny_below (ev_unit r y) e
      exact ⟨i,v,j⟩
    rintro ⟨i,b,h⟩
    refine ⟨b,fun t => ?_⟩
    have s := (cv_le ⟨mesh_mem _,mesh_unit _⟩ (ev_unit r y)).mpr h
    rw [t,cv_zero,value_mesh] at s
    exact (density_pos _).not_ge s
  rw [g]
  exact zero_family (observed_law d) a (section_tiny d ad p u w)

def away (E : M.obj) := ClopenDiff M (IU882.C M) (obsPull M d.G d.B E)

def wrongName (i : N M) := leaks d (inputCell M i) (away d (inputCell M i))

theorem wrong_code : tapeSequence M (wrongName d) := fun i y =>
  leaksV d (inputCellV i) (vClopenDiff (V.const _) (obsPullV _ _ (inputCellV i))) y

theorem wrong_zero (ad : AD M) :
    zeroEvent M (observedMass d) (fun y => ∃ i, wrongName d i y) := by
  apply zero_family (observed_law d) (wrong_code d)
  intro i
  have p := prefix_borel (M:=M) i
  apply section_zero d ad p ((actualBorel_sigma M).2.2.1 _ (pull_borel d.e p))
  have w : TapeMeet M (away d (inputCell M i)) (obsPull M d.G d.B (inputCell M i)) = M.empty := by
    refine eqSub ?_ (subNil _)
    intro a e
    rw [tapeMeet_spec,away,clopenDiff_spec] at e
    exact (e.1.2 e.2).elim
  unfold away at w
  rw [w,d.m.1.2.1]
end IU881.Freeze.Block.Fourier
