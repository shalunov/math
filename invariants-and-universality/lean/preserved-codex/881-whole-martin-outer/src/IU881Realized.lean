import IU881PredictionTail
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

variable {S₁ : N M → M.obj}

def realized (l : N M) (m : Nat) (x : Real M) (n : N M) :=
  rowQ d l m x n (Cyl x (start l m (S n)))

theorem realized_unit (ad : AD M) (l : N M) (m : Nat) (x : Real M) (i : N M) :
    interval (realized d l m x i) :=
  (row_simplex d ad l m x i).1 _ (actual_child l m i x)

def tendsToRow (l : N M) (m : Nat) (T : N M → M.obj) (x : Real M) :=
  ∀ ε : SR M, 0 < ε → ∃ n : N M, ∀ i, n ≤ i →
    (isRevealed m T i → 1 - realized d l m x i < ε) ∧
    (¬isRevealed m T i → density (width M m) - ε < realized d l m x i ∧
      realized d l m x i < density (width M m) + ε)

theorem within_radius (h : distSq r₁ r₂ < δ*δ) (t : 0 < δ) :
    r₂-δ < r₁ ∧ r₁ < r₂+δ := by
  constructor
  · by_contra g
    have z := mul_self_le_mul_self t.le (show δ ≤ r₂-r₁ by grind only)
    unfold distSq at h; grind only
  by_contra g
  exact h.not_ge (mul_self_le_mul_self t.le (show δ ≤ r₁-r₂ by grind only))

theorem tendsToRow_of_series (ad : AD M) (h : series (revealError d l m S₁ x))
    (g : series (freeError d l m S₁ x)) (u : predicts d l m S₁ x) : tendsToRow d l m S₁ x := by
  intro ε q
  obtain ⟨n,f⟩ := u
  have r (i : N M) : 0 ≤ revealError d l m S₁ x i := by
    unfold revealError
    split
    · exact sub_nonneg.mpr ((row_simplex d ad l m x i).1 _ (peak_best _ _ _).1).2
    exact le_rfl
  have v (i : N M) : 0 ≤ freeError d l m S₁ x i := by
    unfold freeError; split
    · exact le_rfl
    exact childVariance_nonneg _ _ _
  obtain ⟨j,t⟩ := h.late r q
  obtain ⟨k,w⟩ := g.late v (mul_pos q q)
  refine ⟨n +ₘ (j +ₘ k),fun i b => ⟨fun p => ?_,fun p => ?_⟩⟩
  · have a := t i (ll (leP _ _) (ll (leQ _ _) b))
    rw [revealError,ite_eq_left p,← f i (ll (leP _ _) b) p] at a
    exact a
  have a := w i (ll (leQ _ _) (ll (leQ _ _) b))
  rw [freeError,ite_eq_right p] at a
  exact within_radius ((childVariance_term (rowQ d l m x i) (actual_child l m i x)).trans_lt a) q

def settled (l : N M) (m : Nat) (T : N M → M.obj) (x : Real M) :=
  CutSummable M (penaltyPath d l m T x) ∧ series (revealError d l m T x) ∧
  series (freeError d l m T x) ∧ predicts d l m T x ∧ tendsToRow d l m T x

theorem settled_full (ad : AD M) (t : realSequence M S₁) (p : conullAt d (straightAt d β m S₁))
    (w : 0 < width M m) :
    conullAt d (settled d (width M β) m S₁) := by
  have r := penalty_series d ad t p w
  have q : conullAt d (fun x => series (revealError d (width M β) m S₁ x)) := by
    obtain ⟨E,e,f⟩ := r
    exact ⟨E,e,fun x h => (two_series d ad w t x (f x h)).1⟩
  obtain ⟨E,e,f⟩ := conullAnd d r (eventually_predicts d ad t w q)
  refine ⟨E,e,fun x h => ?_⟩
  obtain ⟨a,b⟩ := f x h
  obtain ⟨j,k⟩ := two_series d ad w t x a
  exact ⟨a,j,k,b,tendsToRow_of_series d ad j k b⟩
end IU881.Freeze.Block.Fourier
