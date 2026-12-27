import E2Columns
import E2Window

/-! Extract the exponent from the existing alphabet and time scales.
Neither of the two frozen certificates needs a new selection of ell. -/
noncomputable section
namespace ToralAbC.Nested.Budget
open Symbolic Feldman Window Plan

def exponent (u v M N : ℕ) := u+3+v*digits M+(v+1)*digits N
def oldExponent (v : ℕ) := (v+1)*2

theorem enough (u v M N : ℕ) : 2*oldExponent v ≤ exponent u v M N := by
  have h₁ := Nat.mul_le_mul_left v (show 3 ≤ digits M by unfold digits; omega)
  have h₂ := Nat.mul_le_mul_left (v+1) (show 3 ≤ digits N by unfold digits; omega)
  unfold oldExponent exponent; omega

theorem old_power (S : Sizes) {v : ℕ} (hv : S.V = 2^v) :
    S.old^2 = 2^oldExponent v := by
  rw [Sizes.old,hv,← pow_succ',oldExponent,pow_mul 2 (v+1) 2]

theorem column_power (S : Sizes) {u v : ℕ} (hu : S.U = 2^u) (hv : S.V = 2^v)
    (r : ℕ) : S.C r = 2^exponent u v S.M S.N * r^2 := by
  have hx : S.X = 2^(v*digits S.M) := by
    rw [Sizes.X,hv,pow_mul]
  have hy : S.Y = 2^((v+1)*digits S.N) := by
    rw [Sizes.Y,Sizes.old,hv,← pow_succ',pow_mul 2 (v+1) _]
  rw [Sizes.C,width_eq,Sizes.L,hu,hx,hy,exponent,
    pow_add 2 (u+3+v*digits S.M),pow_add 2 (u+3),pow_add 2 u 3]
  ring

theorem size_cert (S : Sizes) {u v n s c : ℕ} (hu : S.U = 2^u) (hv : S.V = 2^v)
    (hs : s = S.old^2) (hc : c = S.C (prime n)) :
    Certificate n (oldExponent v) (exponent u v S.M S.N) s c :=
  ⟨hs.trans (old_power S hv),enough _ _ _ _,hc.trans (column_power S hu hv _)⟩

def Worked (B : Book Bits) (e : Tolerances) (n : ℕ) (S : Sizes) (u v : ℕ) :=
  let R := B.path e
  S.D = Twist.blocks n (R.phase e n).a.q ∧
  S.U = 2^u ∧ S.V = 2^v ∧
  (B.entry e n).c.val = S.C (prime n) ∧
  Stage B e n (oldExponent v) (exponent u v S.M S.N) ∧
  Layout (prime n) S.J S.L (R.step e n).k.val

theorem worked (B : Book Bits) (e : Tolerances) (n : ℕ) (S : Sizes) {u v : ℕ}
    (hd : S.D = Twist.blocks n (((B.path e).phase e n).a.q))
    (hu : S.U = 2^u) (hv : S.V = 2^v)
    (hs : ((B.path e).phase e n).s.val = S.old^2)
    (hc : (B.entry e n).c.val = S.C (prime n)) :
    Worked B e n S u v := by
  refine ⟨hd,hu,hv,hc,stage B e (size_cert S hu hv hs hc),?_⟩
  apply layout S.Jpos (Scale.p_pos _) S.Lpos
  change Twist.blocks n (((B.path e).phase e n).a.q) * (B.entry e n).c.val = _
  rw [← hd,hc,Sizes.C,Sizes.J,mul_assoc]

def windowExponent (n : ℕ) := 2*Scale.R (n+1)^2+1
def secondV := 4*Scale.E 1-1

theorem first_worked (B : Book Bits) (e : Tolerances) :
    Worked (chosen.book B) e 0 chosen.first (windowExponent 0) 5 := by
  apply worked _ _ _ _ rfl rfl rfl rfl
  rw [first_entry]
  rfl

theorem second_worked (B : Book Bits) (e : Tolerances) :
    Worked (chosen.book B) e 1 (chosen.S (chosen.frame B e 1).a) (windowExponent 1) secondV := by
  apply worked _ _ _ _ rfl rfl rfl
  · exact chosen.first_height B e
  · rw [second_entry]
    rfl

theorem carries_first_square (B : Book Bits) (e : Tolerances) :
    (Scale.p 1)^2 * (Scale.p 2)^2 ∣ countAt (chosen.book B) e 1 := by
  let R := (chosen.book B).path e
  have h₀ := (first_worked B e).2.2.2.2.1
  have h₁ := (second_worked B e).2.2.2.2.1
  have hd : (Scale.p 1)^2 ∣ (R.phase e 1).a.q := by
    change (Scale.p 1)^2 ∣ (R.phase e (0+1)).a.q
    rw [h₀.2.2.1,total,columns]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _) _
  rw [h₁.2.1,multiplicity]
  exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right hd _) (dvd_refl _)

end ToralAbC.Nested.Budget
