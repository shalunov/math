import IU881TwoSeries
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

theorem peak_borel {W₁ : N M → Real M → M.obj} {P₁ : N M → Real M → Prop}
    (g : ∀ i, belowWord m a i → UnitRail M (W₁ i))
    (h : ∀ i, belowWord m a i → BTest M (P₁ i)) :
    BTest M (fun y => P₁ (peak m a (fun c => cutVal M (W₁ c y))) y) := by
  induction m generalizing a P₁ with
  | zero => exact h _ rfl
  | succ m ih =>
    let E := fun y i => cutVal M (W₁ i y)
    let r := fun y => peak m (extend a 0) (E y)
    let s := fun y => peak m (extend a 1) (E y)
    have j : ∀ i, belowWord m (extend a 0) i → UnitRail M (W₁ i) := fun _ u => g _ (.inl u)
    have k : ∀ i, belowWord m (extend a 1) i → UnitRail M (W₁ i) := fun _ u => g _ (.inr u)
    have t : BTest M (fun y => E y (s y) ≤ E y (r y)) := by
      apply ih (P₁:=fun i y => E y (s y) ≤ E y i) j
      intro i u
      apply ih (P₁:=fun b y => E y b ≤ E y i) k
      intro b v
      exact ((k b v).r.sub (j i u).r).of_iff fun z => (cv_le (ev_unit (k b v) z) (ev_unit (j i u) z)).symm
    have b := ih j (P₁:=P₁) (fun _ v => h _ (.inl v))
    have c := ih k (P₁:=P₁) (fun _ v => h _ (.inr v))
    apply ((t.conj b).disj (t.neg.conj c)).of_iff
    intro y
    change (_ ∧ P₁ (r y) y ∨ _ ∧ P₁ (s y) y) ↔ P₁ (if E y (s y) ≤ E y (r y) then r y else s y) y
    by_cases e : E y (s y) ≤ E y (r y) <;> simp [e]

def predict (m : Nat) (a : N M) (y : Real M) := peak m a (probs d m a y)
theorem predictV (m : Nat) (g : Num A i) (h : RV A y) :
    Num A (fun x => predict d m (i x) (y x)) :=
  peak_code (j':=fun x => probs d m (i x) (y x)) m g
    (fun j => cutValV (lawV d m (V.const (IU882.C M)) g j h))

theorem predict_borel (ad : AD M) (e : Level k a) (m : Nat) (c : N M) :
    BTest M (fun y => c ≠ predict d m a y) :=
  peak_borel (W₁:=raw d m a) (P₁:=fun b _ => c ≠ b)
    (fun _ u => raw_unit d ad e u) (fun _ _ => test_const M _)

variable {S₁ : N M → M.obj}
def mistake (l : N M) (m : Nat) (T : N M → M.obj) (n c : N M) (y : Real M) :=
  if isRevealed m T n ∧ c ≠ predict d m (Cyl (unword c) (start l m n)) y then CutOne M else M.empty

theorem mistake_ok (ad : AD M) (l : N M) (m : Nat) (t : realSequence M S₁) :
    ChildPay l m (mistake d l m S₁) := by
  refine ⟨fun i j y => V.ite ((isRevealedD t m i).and
    (j.eq (predictV d m (cylD (IU821FO.unwordD j) (startV _ _ i)) y)).neg) (V.const _) (V.const _),
    fun n c _ => ?_⟩
  have e : Level (start l m n) (Cyl (unword c) (start l m n)) := ⟨_,rfl⟩
  have rails_replace {R : Real M → M.obj} (z : CutRails M R) (e : R = mistake d l m S₁ n c) : CutRails M (mistake d l m S₁ n c) := e ▸ z
  have q := CutRails.branch ((test_const M (isRevealed m S₁ n)).conj (predict_borel d ad e m c))
    (fixedRails (cutOne_mem M)) (fixedRails (numerical_zero M))
  refine ⟨?_,fun y => ?_⟩
  · apply rails_replace q
    funext y
    unfold mistake
    by_cases w : isRevealed m S₁ n ∧ c ≠ predict d m (Cyl (unword c) (start l m n)) y <;> simp only [w,ite_false]
  unfold mistake; split
  · exact subId _
  exact subNil _

theorem mistake_forecast (ad : AD M) (l : N M) (m : Nat) (T : N M → M.obj) (x : Real M) (n : N M) :
    cutVal M (forecast d l m (mistake d l m T) n x) = revealError d l m T x n := by
  let a := Cyl x (start l m n)
  let y := observes d x
  have e : Level (start l m n) a := ⟨x,rfl⟩
  have h := raw_typed d ad e m y
  by_cases z : isRevealed m T n
  · have r : charge d m (mistake d l m T) n a y = rest m a (predict d m a y) (fun c => raw d m a c y) := by
      apply tree_congr
      intro c u
      have g := (child_reader e u).1
      simp only [mistake,g,z,true_and]
      by_cases v : c = predict d m a y
      · simp only [ne_eq,v,not_true_eq_false,ite_false]; subst c; exact cut_mul_zero (h _ u)
      simp only [ne_eq,v,not_false_eq_true,ite_true]; exact cut_mul_one (h _ u)
    have v := (peak_best a m (probs d m a y)).1
    have q := (probs_simplex d ad e m y).1 _ v
    rw [revealError,ite_eq_left z]
    change cutVal M (charge d m (mistake d l m T) n a y) = 1-probs d m a y (predict d m a y)
    rw [r,predict,← rest_value d ad e v,cutVal,asNN_v,from_pos (sub_nonneg.mpr q.2)]
  have r : charge d m (mistake d l m T) n a y = M.empty := by
    refine Eq.trans ?_ (tree_zero m a)
    apply tree_congr
    intro c u
    simp only [mistake,z,false_and,ite_false,cut_mul_zero (h _ u)]
  rw [revealError,ite_eq_right z]
  exact (congrArg (cutVal M) r).trans (cv_zero M)
end IU881.Freeze.Block.Fourier
