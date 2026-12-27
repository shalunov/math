import IU881OnFiber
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

theorem two_weighted {a b t u x y f : SR M} (w : 0 ≤ t) (v : 0 ≤ u)
    (p : 0 ≤ x) (q : 0 ≤ y) (g : 0 ≤ f)
    (r : a*a*f ≤ t*x) (s : b*b*f ≤ u*y) :
    (a+b)*(a+b)*f ≤ (t+u)*(x+y) := by
  have l := mul_le_mul_of_nonneg_right r (mul_nonneg (mul_self_nonneg b) g)
  have o := mul_le_mul_of_nonneg_left s (mul_nonneg w p)
  have j := l.trans o
  have h := mul_self_nonneg (t*y-u*x)
  have m : 2*a*b*f ≤ t*y+u*x := by
    by_contra e
    have z := add_nonneg (mul_nonneg w q) (mul_nonneg v p)
    have i := lt_of_not_ge e
    have d := mul_pos (sub_pos.mpr i) (add_pos_of_pos_of_nonneg (z.trans_lt i) z)
    grind only
  grind only

theorem tree_cauchy (w : 0 ≤ δ) (u : ∀ c, belowWord m a c → 0 ≤ K c)
    (p : ∀ c, belowWord m a c → 0 ≤ L₁ c)
    (h : ∀ c, belowWord m a c → J c*J c*δ ≤ K c*L₁ c) :
    branch m a J * branch m a J * δ ≤ branch m a K * branch m a L₁ := by
  induction m generalizing a with
  | zero => exact h _ rfl
  | succ m ih =>
    have e {Q : N M → Prop} (v : ∀ c, belowWord (m+1) a c → Q c) :
        (∀ c, belowWord m (extend a 0) c → Q c) ∧ (∀ c, belowWord m (extend a 1) c → Q c) :=
      ⟨fun _ t => v _ (.inl t),fun _ t => v _ (.inr t)⟩
    exact two_weighted (branch_nonneg (e u).1) (branch_nonneg (e u).2)
      (branch_nonneg (e p).1) (branch_nonneg (e p).2) w
      (ih (e u).1 (e p).1 (e h).1) (ih (e u).2 (e p).2 (e h).2)

theorem variance_formula (p : simplex m a J) :
    branch m a (fun i => J i * J i) = density (width M m) + childVariance m a J := by
  let t := density (width M m)
  have e : branch m a (fun i => J i * J i) =
      branch m a (fun i => distSq (J i) t + (2*t)*J i - t*t) := by
    apply branch_congr
    intro i _
    unfold distSq; grind only
  rw [e,branch_sub,branch_add,branch_scale,p.2,branch_const,← mul_assoc (period _),density_inverse]
  unfold childVariance t; grind only

theorem marked_value (g : BorelProbability M μ) (e : M.mem E (ActualBorel M)) (a : N M) :
    inUnit M (IU823FO.read M μ (marked M a E)) :=
  ⟨g.1.2 _ (marked_borel a e),probability_cut_bounded g (marked_borel a e)⟩

def weight (M : Model.{u}) (μ E : M.obj) (a : N M) := amount M μ (marked M a E)

theorem weightV (μ E : M.obj) (h : Num A i) : SV A (fun t => weight M μ E (i t)) :=
  cutValV ((V.const μ).rd (vTapeMeet (inputCellV h) (V.const _)))

theorem weight_nonneg (μ E : M.obj) (a : N M) : 0 ≤ weight M μ E a := cutVal_nonnegative _

theorem weight_branch (g : BorelProbability M μ) (e : M.mem E (ActualBorel M))
    (h : Level k a) (m : Nat) : branch m a (weight M μ E) = weight M μ E a := by
  induction m generalizing k a with
  | zero => rfl
  | succ m ih =>
    rw [branch,ih (IU821FO.child h (.inl rfl)),ih (IU821FO.child h (.inr rfl))]
    unfold weight amount
    rw [fork_mass g (mark_fork h E) (marked_borel _ e) (marked_borel _ e),
      cv_add (marked_value g e _) (marked_value g e _)]

theorem weight_limit (g : BorelProbability M μ) (e : M.mem E (ActualBorel M))
    (a : N M) : weight M μ E a ≤ amount M μ (inputCell M a) :=
  (cv_le (marked_value g e a) ⟨g.1.2 _ (prefix_borel a),probability_cut_bounded g (prefix_borel a)⟩).mpr
    (probability_mono g (marked_borel a e) (prefix_borel a) (fun _ v => ((tapeMeet_spec _ _ _).mp v).1))
end IU881.Freeze.Block.Fourier
