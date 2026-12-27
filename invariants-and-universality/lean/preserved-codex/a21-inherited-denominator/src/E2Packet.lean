import E2Alignment

/-! Finite histories are indexed before ranks are assigned. The printed J,
its aligned multiple and the internal repetition exponent are distinct. -/
noncomputable section
namespace ToralAbC.Nested.Budget
open Symbolic Feldman Window

structure Demand where
  K : Pos
  P : Pos
  kernel : ℕ
  extraClasses : ℕ
  minWindowsExp : ℕ
  minColumnExp : ℕ
  minCoarse : ℕ
  minFine : ℕ

/-- v is the common coarse digit exponent. The width at the next
substitution has exponent w. The downstream lower bounds may vary by history. -/
structure Packet (ι : Type) where
  n : ℕ
  a : Angle
  b : ℕ
  v : ℕ
  w : ℕ
  positive : 3 ≤ v
  need : ι → Demand

namespace Packet
variable {ι : Type} [Fintype ι] (F : Packet ι)

def upper (g : ι → ℕ) := Finset.univ.sup g
theorem le_upper (g : ι → ℕ) (i : ι) : g i ≤ upper g :=
  Finset.le_sup (f := g) (Finset.mem_univ i)

def u := max (windowExponent F.n) (upper fun i => (F.need i).minWindowsExp)
def J := aligned F.n F.a F.u
def baseNeed := max (8*F.J^6) (2^(8*Scale.E F.n))
def z := F.baseNeed + 2*F.b +
  upper (fun i => 2*(F.need i).kernel + (F.need i).minColumnExp)
def U₁ := F.J * (2 * (4*2^F.z))

theorem window_floor : windowExponent F.n ≤ F.u := le_max_left _ _
theorem Jpos : 0 < F.J := aligned_pos _ _ _
theorem Jlarge : 2*Scale.R (F.n+1)^2 < F.J := by
  have h := F.window_floor
  have hd : 0 < Twist.blocks F.n F.a.q := Nat.mul_pos (pow_pos (by decide) _) F.a.pos
  exact (Scale.Jmin_big _).trans_le ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h).trans
    (Nat.le_mul_of_pos_left _ hd))

theorem z_bounds (i : ι) :
    2*(F.need i).kernel + (F.need i).minColumnExp ≤ F.z :=
  le_trans (le_upper (fun j => 2*(F.need j).kernel + (F.need j).minColumnExp) i) (Nat.le_add_left _ _)

theorem repeat_adequate :
    8*F.J^6 ≤ 2^F.z ∧ 2^(8*Scale.E F.n) ≤ 2^F.z ∧ 2*F.b ≤ F.z := by
  have h : F.baseNeed ≤ 2^F.z := le_trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) Nat.lt_two_pow_self.le
  exact ⟨(le_max_left _ _).trans h,(le_max_right _ _).trans h,
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)⟩

theorem U₁_bound :
    2*(Scale.R (F.n+1))^2 ≤ F.U₁ ∧
    2*(2*F.J^3)^2 ≤ F.U₁ ∧ 2^(8*Scale.E F.n) ≤ F.U₁ := by
  have h₁ : F.J ≤ F.U₁ := Nat.le_mul_of_pos_right _ (by positivity)
  have h₂ : 2^F.z ≤ F.U₁ :=
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))).trans (Nat.le_mul_of_pos_left _ F.Jpos)
  rw [show 2*(2*F.J^3)^2 = 8*F.J^6 by ring]
  exact ⟨F.Jlarge.le.trans h₁,F.repeat_adequate.1.trans h₂,F.repeat_adequate.2.1.trans h₂⟩

theorem repeat_div (i : ι) :
    Twist.blocks F.n F.a.q * 2^(2*(F.need i).kernel) ∣ F.U₁ := by
  have h := F.z_bounds i
  unfold U₁ J aligned
  rw [mul_assoc]
  exact Nat.mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _) _)

/-- The shapes identify actual rank domains. Their unpadded C values
are never used as the packet length. -/
def shape (i : ι) : Sizes where
  D := Twist.blocks F.n F.a.q
  U := 2^F.u
  V := 2^F.v
  K := (F.need i).K.val
  B := (F.need i).P.val
  stripes := Rows.blocks_ge _ _
  even := by rw [Twist.blocks_eq];exact ⟨2*Twist.M F.n F.a.q,by ring⟩
  repeats := pow_pos (by decide) _
  many := by
    have : 3 ≤ F.v := F.positive
    exact le_trans (by decide : 8 ≤ (2:ℕ)^3) (Nat.pow_le_pow_right (by decide) this)
  seeds := (F.need i).K.property
  labels := (F.need i).P.property

def coarseSize (i : ι) := max ((F.shape i).M * 2^F.z) (F.need i).minCoarse
abbrev Coarse := Σ i, Fin (F.coarseSize i)
def M := Fintype.card F.Coarse + 1 + upper (fun i => 2*(F.v+(F.need i).extraClasses))
def X := (2^F.v)^digits F.M
def U₂ := F.U₁*F.X

def nextRankSize (i : ι) (x : ℕ) :=
  2*((2*(F.need i).K.val*(F.need i).P.val)*(F.J*(2*(4*x))))
def fineSize (i : ι) := max ((F.need i).K.val*(F.need i).P.val*F.U₂)
  (max (F.nextRankSize i F.X * 2^F.z) (F.need i).minFine)
abbrev Fine := Σ i, Fin (F.fineSize i)
def N := Fintype.card F.Fine + 1
def Y := (2^F.w)^digits F.N
def T₁ (t : ℕ) := t*F.Y
def L := 4*2^F.z*F.X*F.Y
def A := F.u+3+F.z+F.v*digits F.M+F.w*digits F.N
def c := columns F.n F.A
def k := total F.n F.a F.A

end Packet
end ToralAbC.Nested.Budget
