import ICSemiring
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

noncomputable section
variable {h : ZF z w}

/-- Rational presentations. Equality of presentations is not used to compare values. -/
structure Q (h : ZF z w) where
  n : NN h
  d : NN h
  pos : 0 < d

namespace Q
variable {a b c d : Q h}
instance : Zero (Q h) := ⟨⟨0,1,zero_lt_one⟩⟩
instance : One (Q h) := ⟨⟨1,1,zero_lt_one⟩⟩
instance : Add (Q h) := ⟨fun a b => ⟨a.n * b.d + b.n * a.d, a.d * b.d, mul_pos a.pos b.pos⟩⟩
instance : Mul (Q h) := ⟨fun a b => ⟨a.n * b.n, a.d * b.d, mul_pos a.pos b.pos⟩⟩
instance : LT (Q h) := ⟨fun a b => a.n * b.d < b.n * a.d⟩
instance : LE (Q h) := ⟨fun a b => a.n * b.d ≤ b.n * a.d⟩

theorem compare (a b : Q h) : a < b ↔ a.n * b.d < b.n * a.d := Iff.rfl
theorem compareLe (a b : Q h) : a ≤ b ↔ a.n * b.d ≤ b.n * a.d := Iff.rfl

instance : Preorder (Q h) where
  le_refl a := le_refl (a.n*a.d)
  le_trans a b c ab bc := by
    rw [compareLe,← mul_le_mul_iff_left₀ b.pos]
    calc
      _ = a.n * b.d * c.d := by ac_rfl
      _ ≤ b.n * a.d * c.d := mul_le_mul_of_nonneg_right ab c.pos.le
      _ = b.n * c.d * a.d := by ac_rfl
      _ ≤ c.n * b.d * a.d := mul_le_mul_of_nonneg_right bc a.pos.le
      _ = _ := by ac_rfl
  lt_iff_le_not_ge a b := by rw [compare,compareLe,compareLe,lt_iff_le_not_ge]


theorem ratOf (q : Q h) : rat z w q.n.val q.d.val :=
  ⟨q.n.nat,q.d.nat,NN.ne_zero q.pos⟩

def ofRat {a b : V} (h : ZF z w) (p : rat z w a b) : Q h :=
  ⟨⟨a,p.1⟩,⟨b,p.2.1⟩,(h.zeroLe p.2.1).resolve_right p.2.2⟩

theorem le_of_not_lt (ab : ¬a < b) : b ≤ a := _root_.le_of_not_gt (show ¬a.n*b.d < b.n*a.d from ab)
theorem compareOr (a b : Q h) : a < b ∨ b ≤ a := lt_or_ge (a.n*b.d) (b.n*a.d)
theorem nonneg (q : Q h) : 0 ≤ q := by
  change (0 : NN h) * q.d ≤ q.n * 1
  rw [zero_mul,mul_one]; exact NN.nonneg _
theorem positive (q : Q h) : 0 < q ↔ 0 < q.n := by
  change (0 : NN h) * q.d < q.n * 1 ↔ _
  rw [zero_mul,mul_one]
theorem ltOne (q : Q h) : q < 1 ↔ q.n < q.d := by
  change q.n * 1 < 1 * q.d ↔ _
  rw [mul_one,one_mul]

theorem plusLe (ab : a ≤ b) (cd : c ≤ d) : a + c ≤ b + d := by
  change (a.n*c.d+c.n*a.d)*(b.d*d.d) ≤ (b.n*d.d+d.n*b.d)*(a.d*c.d)
  rw [add_mul,add_mul]
  apply add_le_add
  · calc
      _ = (a.n*b.d)*(c.d*d.d) := by ac_rfl
      _ ≤ (b.n*a.d)*(c.d*d.d) := mul_le_mul_of_nonneg_right ab (NN.nonneg _)
      _ = _ := by ac_rfl
  · calc
      _ = (c.n*d.d)*(a.d*b.d) := by ac_rfl
      _ ≤ (d.n*c.d)*(a.d*b.d) := mul_le_mul_of_nonneg_right cd (NN.nonneg _)
      _ = _ := by ac_rfl

theorem plusLt (ab : a < b) (cd : c ≤ d) : a + c < b + d := by
  change (a.n*c.d+c.n*a.d)*(b.d*d.d) < (b.n*d.d+d.n*b.d)*(a.d*c.d)
  rw [add_mul,add_mul]
  apply add_lt_add_of_lt_of_le
  · calc
      _ = (a.n*b.d)*(c.d*d.d) := by ac_rfl
      _ < (b.n*a.d)*(c.d*d.d) := mul_lt_mul_of_pos_right ab (mul_pos c.pos d.pos)
      _ = _ := by ac_rfl
  · calc
      _ = (c.n*d.d)*(a.d*b.d) := by ac_rfl
      _ ≤ (d.n*c.d)*(a.d*b.d) := mul_le_mul_of_nonneg_right cd (NN.nonneg _)
      _ = _ := by ac_rfl

theorem plusSelf (a b : Q h) : a ≤ a + b := by
  change a.n*(a.d*b.d) ≤ (a.n*b.d+b.n*a.d)*a.d
  rw [add_mul]
  exact le_trans (le_of_eq (show a.n * (a.d * b.d) = a.n*b.d*a.d by ac_rfl))
    (le_add_of_nonneg_right (NN.nonneg _))

theorem selfPlus (a b : Q h) : b ≤ a + b := by
  change b.n*(a.d*b.d) ≤ (a.n*b.d+b.n*a.d)*b.d
  rw [add_mul]
  exact le_trans (le_of_eq (show b.n * (a.d * b.d) = b.n*a.d*b.d by ac_rfl))
    (le_add_of_nonneg_left (NN.nonneg _))

theorem interpolate (ab : a < b) : ∃ c, a < c ∧ c < b := by
  have pos := mul_pos a.pos b.pos
  let c : Q h := ⟨a.n*b.d+b.n*a.d,a.d*b.d + a.d*b.d,add_pos pos pos⟩
  have lt : a.n*b.d < b.n*a.d := ab
  refine ⟨c,?_,?_⟩
  · change a.n * (a.d*b.d+a.d*b.d) < (a.n*b.d+b.n*a.d)*a.d
    rw [mul_add,add_mul,← mul_assoc, mul_right_comm a.n a.d b.d]
    exact add_lt_add_right (mul_lt_mul_of_pos_right lt a.pos) _
  · change (a.n*b.d+b.n*a.d)*b.d < b.n * (a.d*b.d+a.d*b.d)
    rw [mul_add,add_mul,← mul_assoc]
    exact add_lt_add_left (mul_lt_mul_of_pos_right lt b.pos) _

theorem cancelDen {m : NN h} (hm : 0 < m) (i j : NN h) (q : Q h) :
    q < (⟨i,m,hm⟩ : Q h) + ⟨j,m,hm⟩ ↔ q.n*m < (i+j)*q.d := by
  change q.n * (m*m) < (i*m+j*m)*q.d ↔ _
  rw [← add_mul,← mul_assoc,mul_right_comm (i+j),mul_lt_mul_iff_left₀ hm]

def scale (a : Q h) (t : NN h) (ht : 0 < t) : Q h :=
  ⟨a.n*t,a.d*t,mul_pos a.pos ht⟩
theorem scaleLe (a : Q h) (t : NN h) (ht : 0 < t) : scale a t ht ≤ a := by
  rw [compareLe]; unfold scale; dsimp; exact le_of_eq (by ac_rfl)

theorem common (a b : Q h) :
    ∃ (i j m : NN h) (hm : 0 < m), (⟨i,m,hm⟩ : Q h) ≤ a ∧ (⟨j,m,hm⟩ : Q h) ≤ b ∧
      a + b ≤ (⟨i,m,hm⟩ : Q h) + ⟨j,m,hm⟩ := by
  let m := a.d*b.d
  have hm := mul_pos a.pos b.pos
  refine ⟨a.n*b.d,b.n*a.d,m,hm,scaleLe a _ b.pos,?_,?_⟩
  · change b.n * a.d * b.d ≤ b.n * (a.d * b.d)
    rw [mul_assoc]
  · change (a.n*b.d+b.n*a.d)*(m*m) ≤ (a.n*b.d*m+b.n*a.d*m)*m
    rw [← add_mul,← mul_assoc]
end Q
end
end IU842
