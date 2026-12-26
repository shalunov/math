import L821Pieces

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z} {z : ZFModel M}

variable {X Y W : Type} [GameData M X] [GameData M Y] [GameData M W]
open InvariantsUniversality.Chapter8.ClassHitTests
open scoped ENNReal

open MeasureTheory

def tiny (k : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞)^k
theorem tiny_pos (k : ℕ) : 0 < tiny k := pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp))
theorem tiny_sum (k : ℕ) : (∑' n, tiny (k+(n+1))) = tiny k := by
  have e (n : ℕ) : tiny (k+(n+1)) = tiny k * ((2⁻¹ : ℝ≥0∞)^n * 2⁻¹) := by
    rw [tiny,pow_add,pow_succ,tiny]
  simp only [e,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two]
  rw [ENNReal.mul_inv_cancel (by simp) (by simp),mul_one]

def exponents (k n : ℕ) := (k+(n+1)) + 2*(n+1)

theorem exponents_in (z : ZFModel M) (k : ℕ) : playIn M (exponents k) := by
  let n := (IFun.id z ℕ).add (IFun.const z ℕ (1:ℕ))
  exact (((IFun.const z ℕ k).add n).add ((IFun.const z ℕ (2:ℕ)).mul n)).play

theorem total_budget (k : ℕ) :
    (∑' n, (4:ℝ≥0∞)^(n+1)*scale (exponents k) n) = tiny k := by
  rw [← tiny_sum k]
  refine tsum_congr fun n => ?_
  rw [scale,exponents,pow_add (2⁻¹ : ℝ≥0∞),pow_mul]
  have t : (2⁻¹ : ℝ≥0∞)^2 = (4:ℝ≥0∞)⁻¹ := by rw [← ENNReal.inv_pow]; norm_num
  rw [t,← ENNReal.inv_pow,← ENNReal.inv_pow]
  calc
    _ = ((4:ℝ≥0∞)^(n+1) * ((4:ℝ≥0∞)^(n+1))⁻¹) * ((2:ℝ≥0∞)^(k+(n+1)))⁻¹ := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel (by simp) (by simp),one_mul,tiny,ENNReal.inv_pow]

theorem positive_piece (z : ZFModel M) (ad : AD M) {R : Z} (r : R ∈ M)
    (tot : Total M R) {A : Basis} (a : pool M A ∈ M)
    (mass : fairHaar (basicOpen A)ᶜ ≠ 0) :
    ∃ c : Piece M, Works R c ∧ fairHaar (onSet c) ≠ 0 ∧
      ∀ x, realIn M x → x ∈ onSet c → x ∉ basicOpen A := by
  obtain ⟨k,l⟩ := ENNReal.exists_inv_two_pow_lt mass
  have sm := (total_budget k).trans_lt l
  obtain ⟨s,h,w⟩ := first_wins z ad r tot a (exponents_in z k) sm
  exact internal_piece z h (exponents_in z k) w

theorem omit_open (c : Piece M) : IsOpen (omitSet c) := basis_open _
theorem on_closed (c : Piece M) : IsClosed (onSet c) := (omit_open c).isClosed_compl

theorem internal_disjoint (z : ZFModel M) {c d : Piece M}
    (h : ∀ x, realIn M x → x ∈ onSet c → x ∉ onSet d) :
    Disjoint (onSet c) (onSet d) := by
  have a : IPred z c.1.val := ⟨c.1.property⟩
  have b : IPred z d.1.val := ⟨d.1.property⟩
  let B := fun (_ : ℕ) (w : Word) => c.1.val w ∨ d.1.val w
  have m := IPred.toOpen (B:=B) ((a.or b).pull (IFun.snd z ℕ Word))
  apply Set.disjoint_left.mpr
  intro x hx hy
  have bad : ∀ i, x ∉ basicOpen (B i) := by
    rintro i ⟨w,u,t⟩
    exact u.elim (fun p => hx ⟨w,p,t⟩) (fun p => hy ⟨w,p,t⟩)
  obtain ⟨y,ry,p⟩ := reflect_avoidance z m bad
  apply h y ry
  · rintro ⟨w,l,t⟩
    exact p 0 ⟨w,Or.inl l,t⟩
  · rintro ⟨w,l,t⟩
    exact p 0 ⟨w,Or.inr l,t⟩

end IU821Internal

