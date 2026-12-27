import IU881RailStable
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

theorem step_nonnegative (n : N M) : 0 ≤ density n := embed_nonneg _
theorem step_raw (n : N M) : (density n).pos.v = mesh n := rfl

theorem scale_vanish (h : 0 ≤ δ) (p : ∀ n : N M, s₁ ≤ s₂ + δ * density n) :
    s₁ ≤ s₂ := by
  by_contra bad
  have l : 0 < s₁ - s₂ := by grind only
  have w : 0 < (s₁-s₂).pos := by
    apply lt_of_not_ge; intro b
    have v := (embed_le (u:=(s₁-s₂).pos) (v:=0)).mpr b
    rw [from_pos l.le] at v
    exact l.not_ge v
  obtain ⟨q,u⟩ := nn_gap w
  rw [zero_add] at u
  obtain ⟨r,z⟩ := δ.pos.bound
  let n := (qDiv q r).den
  have g : QLt (qMul (dyQ n 0) r) q := q_lt_div_iff.mp (mesh_small (qDiv q r))
  have j : rat (qMul (dyQ n 0) r) < rat q := by
    apply lt_of_not_ge; intro t
    have v := t _ ((rationalCut_has _ _).mpr g)
    exact qLt_irrefl _ ((rationalCut_has _ _).mp v)
  have a := nn_scale (show δ.pos ≤ rat r from z) (rat (dyQ n 0))
  rw [show rat (dyQ n 0) * rat r = rat (qMul (dyQ n 0) r) from NN.ext (cut_mul_rational _ _)] at a
  have t := (a.trans_lt j).trans_le u
  have o : embed (rat (dyQ n 0) * δ.pos) < embed (s₁ - s₂).pos :=
    lt_of_not_ge (fun e => t.not_ge (embed_le.mp e))
  rw [embed_mul,from_pos h,from_pos l.le] at o
  have m := p n
  change density n * δ < _ at o
  grind only

theorem add_test (p : inUnit M X) (q : inUnit M Y) (h : 0 ≤ δ) :
    M.sub X (CutAdd M Y δ.pos.v) ↔ cutVal M X ≤ cutVal M Y + δ := by
  rw [← from_order (cutVal_nonnegative _) (add_nonneg (cutVal_nonnegative _) h),
    ← from_sum (cutVal_nonnegative _) h,cv_raw p,cv_raw q]

theorem integ_split (d : NativeFair M μ) (p : UnitRail M P)
    (e : M.mem E (ActualBorel M)) (b : M.mem B (ActualBorel M)) :
    integ M μ P E = integ M μ P (ClopenDiff M E B) + integ M μ P (TapeMeet M E B) := by
  have y := integral_add p d
  have t := borel_meet e b
  have f : ClopenDiff M E (TapeMeet M E B) = ClopenDiff M E B := by
    apply M.ext; intro z; simp only [clopenDiff_spec,tapeMeet_spec]; tauto
  unfold integ
  rw [finite_split y.law e t (fun _ h => ((tapeMeet_spec _ _ _).mp h).1),f,
    cv_add (y.unit (borel_diff_two e b)) (y.unit t)]

theorem integ_error (d : NativeFair M μ) (p : UnitRail M P) (q : UnitRail M Q)
    (e : M.mem E (ActualBorel M)) (b : tiny M μ B n) (w : 0 ≤ δ)
    (r : ∀ z : Real M, ¬ M.mem z.v B → cutVal M (P z) ≤ cutVal M (Q z) + δ) :
    integ M μ P E ≤ integ M μ Q E + (δ + density n) := by
  have t := borel_diff_two e b.1
  have v := borel_meet e b.1
  have g := prob_finite_cut d.1
  have a : integ M μ P (ClopenDiff M E B) ≤ integ M μ Q (ClopenDiff M E B) + δ := by
    apply (add_test ((integral_add p d).unit t) ((integral_add q d).unit t) w).mp
    apply rail_with_error p q g t δ.pos.ok
    intro z u
    exact (add_test ⟨p.r.cut _,p.b _⟩ ⟨q.r.cut _,q.b _⟩ w).mpr
      (r z ((clopenDiff_spec _ _ _).mp u).2)
  have j : integ M μ P (TapeMeet M E B) ≤ density n := by
    apply (from_order (cutVal_nonnegative _) (step_nonnegative n)).mp
    rw [cv_raw ((integral_add p d).unit v)]
    exact subChain (rail_dom p g v) (subChain (probability_mono d.1 v b.1
      (fun _ u => ((tapeMeet_spec _ _ _).mp u).2)) b.2)
  rw [integ_split d p e b.1,integ_split d q e b.1]
  have l : 0 ≤ integ M μ Q (TapeMeet M E B) := cutVal_nonnegative _
  grind only

def Near (M : Model.{u}) (μ : M.obj) (n : N M) (δ : SR M) (P Q : Real M → M.obj) :=
  ∃ B, tiny M μ B n ∧ ∀ z : Real M, ¬ M.mem z.v B →
    cutVal M (P z) ≤ cutVal M (Q z) + δ ∧ cutVal M (Q z) ≤ cutVal M (P z) + δ

theorem Near.swap (h : Near M μ n δ P Q) : Near M μ n δ Q P := by
  obtain ⟨B,b,g⟩ := h
  exact ⟨B,b,fun z t => (g z t).symm⟩

theorem Near.bound (h : Near M μ n δ P Q) (d : NativeFair M μ) (p : UnitRail M P) (q : UnitRail M Q)
    (e : M.mem E (ActualBorel M)) (w : 0 ≤ δ) :
    integ M μ P E ≤ integ M μ Q E + (δ + density n) := by
  obtain ⟨B,b,g⟩ := h
  exact integ_error d p q e b w (fun z t => (g z t).1)

theorem Near.act (h : Near M μ n δ P Q) (d : NativeFair M μ) (T : Motion l m) :
    Near M μ n δ (action T P) (action T Q) := by
  obtain ⟨B,b,g⟩ := h
  have j := T.law d b.1
  exact ⟨_,⟨j.1,by rw [j.2]; exact b.2⟩,fun z t => g _ (fun e => t ((T.mem _ _).mpr e))⟩

theorem near_local (d : NativeFair M μ) (p : UnitRail M P) (k : N M) :
    ∃ Q, UnitRail M Q ∧ Near M μ k (density k) P Q ∧
      ∃ n : N M, ∀ x y : Real M, Cyl x n = Cyl y n → Q x = Q y := by
  obtain ⟨B,b,n,f⟩ := stable_bins d p k (pow k) k
  have q := unit_local p B k n
  refine ⟨_,q,⟨B,b,fun x h => ?_⟩,n,rail_localized P B k n⟩
  obtain ⟨u,v⟩ := local_bounds p f h
  have x₁ : inUnit M (P x) := ⟨p.r.cut _,p.b _⟩
  have y₁ : inUnit M (localRail P B k n x) := ⟨q.r.cut _,q.b _⟩
  exact ⟨(add_test x₁ y₁ (step_nonnegative k)).mp v,
    le_trans ((cv_le y₁ x₁).mpr u) (le_add_of_nonneg_right (step_nonnegative k))⟩
end IU881.Freeze.Block.Fourier
