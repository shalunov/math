import IU822Internal

/-! Nonnegative rational representatives over the internal natural numbers.
Cross products compare values without reducing representatives. -/
namespace IU822Internal.Fair
open FirstOrder FirstOrder.Language DiagProb Budget
universe u
variable {M : Type u} [L.Structure M]
noncomputable section

structure Q (h : M ⊨ zf) where
  a : Num h
  b : Num h
  pos : 0 < b

namespace Q
variable {h : M ⊨ zf}

theorem ext {x y : Q h} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x
  cases y
  cases ha
  cases hb
  rfl

instance : Preorder (Q h) where
  le x y := x.a * y.b ≤ y.a * x.b
  lt x y := x.a * y.b < y.a * x.b
  le_refl _ := le_rfl
  le_trans x y z hxy hyz := by
    apply (mul_le_mul_iff_left₀ y.pos).mp
    calc
      x.a * z.b * y.b = x.a * y.b * z.b := by ac_rfl
      _ ≤ y.a * x.b * z.b := mul_le_mul_of_nonneg_right hxy z.pos.le
      _ = y.a * z.b * x.b := by ac_rfl
      _ ≤ z.a * y.b * x.b := mul_le_mul_of_nonneg_right hyz x.pos.le
      _ = z.a * x.b * y.b := by ac_rfl
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge

theorem le_iff (x y : Q h) : x ≤ y ↔ x.a * y.b ≤ y.a * x.b := Iff.rfl
theorem lt_iff (x y : Q h) : x < y ↔ x.a * y.b < y.a * x.b := Iff.rfl
theorem ratio_iff (x y : Q h) :
    ratioLT x.a.val x.b.val y.a.val y.b.val ↔ x < y := Num.ratio
theorem frac (x : Q h) : fraction x.a.val x.b.val := Num.frac _ x.pos

theorem total (x y : Q h) : x ≤ y ∨ y ≤ x :=
  le_total (x.a * y.b) (y.a * x.b)

instance : Std.Total (α := Q h) (· ≤ ·) := ⟨total⟩

theorem lt_or_ge (x y : Q h) : x < y ∨ y ≤ x :=
  _root_.lt_or_ge (x.a * y.b) (y.a * x.b)

theorem not_lt {x y : Q h} : ¬ x < y ↔ y ≤ x := by
  rw [lt_iff,le_iff,_root_.not_lt]

theorem not_le {x y : Q h} : ¬ x ≤ y ↔ y < x := by
  rw [le_iff,lt_iff,_root_.not_le]

instance : Zero (Q h) := ⟨⟨0,1,(0 : Num h).npos⟩⟩
instance : One (Q h) := ⟨⟨1,1,(0 : Num h).npos⟩⟩
instance : Add (Q h) := ⟨fun x y =>
  ⟨x.a * y.b + y.a * x.b, x.b * y.b, mul_pos x.pos y.pos⟩⟩

@[simp] theorem zero_a : (0 : Q h).a = 0 := rfl
@[simp] theorem zero_b : (0 : Q h).b = 1 := rfl
@[simp] theorem one_a : (1 : Q h).a = 1 := rfl
@[simp] theorem one_b : (1 : Q h).b = 1 := rfl
theorem add_a (x y : Q h) : (x + y).a = x.a * y.b + y.a * x.b := rfl
theorem add_b (x y : Q h) : (x + y).b = x.b * y.b := rfl

instance : AddCommMonoid (Q h) where
  add_assoc x y z := by
    apply ext
    · simp only [add_a,add_b,add_mul]
      ac_rfl
    · exact mul_assoc _ _ _
  add_comm x y := ext (add_comm _ _) (mul_comm _ _)
  zero_add x := by
    apply ext <;> simp [add_a,add_b]
  add_zero x := by
    apply ext <;> simp [add_a,add_b]
  nsmul := nsmulRec

theorem nonneg (x : Q h) : 0 ≤ x := by
  rw [le_iff,zero_a,zero_b,zero_mul,mul_one]
  exact x.a.nonneg

theorem pos_iff (x : Q h) : 0 < x ↔ 0 < x.a := by
  rw [lt_iff,zero_a,zero_b,zero_mul,mul_one]

theorem zero_lt_one : (0 : Q h) < 1 := (pos_iff _).mpr (0 : Num h).npos

theorem add_le_add_iff_left (x : Q h) {y z : Q h} :
    x + y ≤ x + z ↔ y ≤ z := by
  rw [le_iff,le_iff,add_a,add_a,add_b,add_b,add_mul,add_mul]
  have h₁ : x.a * z.b * (x.b * y.b) = x.a * y.b * (x.b * z.b) := by ac_rfl
  have h₂ : y.a * x.b * (x.b * z.b) = y.a * z.b * (x.b * x.b) := by ac_rfl
  have h₃ : z.a * x.b * (x.b * y.b) = z.a * y.b * (x.b * x.b) := by ac_rfl
  rw [h₁,h₂,h₃,_root_.add_le_add_iff_left,mul_le_mul_iff_left₀ (mul_pos x.pos x.pos)]

theorem add_le_add_iff_right (x : Q h) {y z : Q h} :
    y + x ≤ z + x ↔ y ≤ z := by
  rw [add_comm y,add_comm z,add_le_add_iff_left]

instance : IsOrderedCancelAddMonoid (Q h) where
  add_le_add_left _ _ he c := (add_le_add_iff_right c).mpr he
  le_of_add_le_add_left a _ _ he := (add_le_add_iff_left a).mp he

theorem add_lt_add_iff_left (x : Q h) {y z : Q h} :
    x + y < x + z ↔ y < z := by
  rw [← not_le,add_le_add_iff_left,not_le]

theorem add_lt_add_iff_right (x : Q h) {y z : Q h} :
    y + x < z + x ↔ y < z := by
  rw [← not_le,add_le_add_iff_right,not_le]

theorem add_le_add {x y u v : Q h} (hxy : x ≤ y) (huv : u ≤ v) : x + u ≤ y + v :=
  ((add_le_add_iff_right u).mpr hxy).trans ((add_le_add_iff_left y).mpr huv)

theorem add_lt_add_of_lt_of_le {x y u v : Q h} (hxy : x < y) (huv : u ≤ v) :
    x + u < y + v :=
  lt_of_lt_of_le ((add_lt_add_iff_right u).mpr hxy) ((add_le_add_iff_left y).mpr huv)

theorem add_lt_add_of_le_of_lt {x y u v : Q h} (hxy : x ≤ y) (huv : u < v) :
    x + u < y + v :=
  lt_of_le_of_lt ((add_le_add_iff_right u).mpr hxy) ((add_lt_add_iff_left y).mpr huv)

theorem add_lt_add {x y u v : Q h} (hxy : x < y) (huv : u < v) : x + u < y + v :=
  add_lt_add_of_lt_of_le hxy huv.le

instance : AddLeftStrictMono (Q h) :=
  ⟨fun a _ _ hbc => (add_lt_add_iff_left a).mpr hbc⟩
instance : AddRightStrictMono (Q h) :=
  ⟨fun a _ _ hbc => (add_lt_add_iff_right a).mpr hbc⟩
instance : AddLeftReflectLT (Q h) :=
  ⟨fun a _ _ hbc => (add_lt_add_iff_left a).mp hbc⟩
instance : AddRightReflectLT (Q h) :=
  ⟨fun a _ _ hbc => (add_lt_add_iff_right a).mp hbc⟩

theorem equiv_iff (x y : Q h) : (x ≤ y ∧ y ≤ x) ↔ x.a * y.b = y.a * x.b :=
  ⟨fun he => le_antisymm he.1 he.2,fun e => ⟨e.le,e.ge⟩⟩

theorem common (x y : Q h) :
    ∃ a c d : Num h, ∃ hd : 0 < d,
      (x ≤ ⟨a,d,hd⟩ ∧ (⟨a,d,hd⟩ : Q h) ≤ x) ∧
      (y ≤ ⟨c,d,hd⟩ ∧ (⟨c,d,hd⟩ : Q h) ≤ y) := by
  refine ⟨x.a*y.b,y.a*x.b,x.b*y.b,mul_pos x.pos y.pos,?_,?_⟩
  · apply (equiv_iff _ _).mpr
    change x.a * (x.b * y.b) = x.a * y.b * x.b
    ac_rfl
  · apply (equiv_iff _ _).mpr
    change y.a * (x.b * y.b) = y.a * x.b * y.b
    ac_rfl

theorem le_same {a c d : Num h} {hd : 0 < d} :
    (⟨a,d,hd⟩ : Q h) ≤ ⟨c,d,hd⟩ ↔ a ≤ c := mul_le_mul_iff_left₀ hd

theorem lt_same {a c d : Num h} {hd : 0 < d} :
    (⟨a,d,hd⟩ : Q h) < ⟨c,d,hd⟩ ↔ a < c := mul_lt_mul_iff_left₀ hd

theorem add_same (a c : Num h) {d : Num h} (hd : 0 < d) :
    ((⟨a,d,hd⟩ : Q h) + ⟨c,d,hd⟩ ≤ ⟨a+c,d,hd⟩) ∧
    ((⟨a+c,d,hd⟩ : Q h) ≤ ⟨a,d,hd⟩ + ⟨c,d,hd⟩) := by
  apply (equiv_iff _ _).mpr
  change (a * d + c * d) * d = (a + c) * (d * d)
  rw [← add_mul,mul_assoc]

theorem delta {x y : Q h} (hxy : x < y) :
    ∃ t : Q h, 0 < t ∧ x + t ≤ y ∧ y ≤ x + t := by
  obtain ⟨a,c,d,hd,hx,hy⟩ := common x y
  have hac : a < c := (lt_same (hd := hd)).mp
    (lt_of_le_of_lt hx.2 (lt_of_lt_of_le hxy hy.1))
  obtain ⟨b,hb,he⟩ := Num.delta hac
  subst c
  let t : Q h := ⟨b,d,hd⟩
  have heq := add_same a b hd
  exact ⟨t,(pos_iff t).mpr hb,
    (add_le_add hx.1 (le_refl t)).trans (heq.1.trans hy.2),
    hy.1.trans (heq.2.trans (add_le_add hx.2 (le_refl t)))⟩

theorem small_twice {x : Q h} (hx : 0 < x) :
    ∃ e : Q h, 0 < e ∧ e + e < x := by
  have ha := (pos_iff x).mp hx
  let d := x.b + x.b + x.b
  have hd : 0 < d := add_pos (add_pos x.pos x.pos) x.pos
  let e : Q h := ⟨x.a,d,hd⟩
  refine ⟨e,(pos_iff e).mpr ha,lt_of_le_of_lt (add_same x.a x.a hd).1 ?_⟩
  change (x.a + x.a) * x.b < x.a * (x.b + x.b + x.b)
  rw [add_mul,mul_add,mul_add]
  exact Num.inc _ (mul_pos ha x.pos)

theorem gap {x y : Q h} (hxy : x < y) :
    ∃ e : Q h, 0 < e ∧ x + e + e < y := by
  obtain ⟨t,ht,hle,_⟩ := delta hxy
  obtain ⟨e,he,hee⟩ := small_twice ht
  refine ⟨e,he,?_⟩
  rw [add_assoc]
  exact lt_of_lt_of_le ((add_lt_add_iff_left x).mpr hee) hle

theorem recip_small {e : Q h} (he : 0 < e) :
    ∃ d : Num h, ∃ hd : 0 < d, (⟨1,d,hd⟩ : Q h) < e := by
  refine ⟨e.b.next,e.b.npos,?_⟩
  change 1 * e.b < e.a * e.b.next
  rw [one_mul]
  exact lt_of_lt_of_le e.b.less_next (show e.b.next ≤ e.a * e.b.next from
    Maximal.mul_lower h (Num.nz ((pos_iff _).mp he)) (Num.muls _ _))


/-- The positive charge for index i and the sum up to but excluding i. -/
def fee {d : Num h} (hd : 0 < d) (i : Num h) : Q h :=
  ⟨1,d * i.next * i.next.next,mul_pos (mul_pos hd i.npos) i.next.npos⟩

def spent {d : Num h} (hd : 0 < d) (i : Num h) : Q h :=
  ⟨i,d * i.next,mul_pos hd i.npos⟩

theorem fee_pos {d : Num h} (hd : 0 < d) (i : Num h) :
    0 < fee hd i := (pos_iff _).mpr (0 : Num h).npos

theorem spent_zero {d : Num h} (hd : 0 < d) :
    spent hd 0 ≤ 0 ∧ 0 ≤ spent hd 0 := by
  apply (equiv_iff _ _).mpr
  change 0 * (1 : Num h) = 0 * (d * (0 : Num h).next)
  rw [zero_mul,zero_mul]

theorem spent_step {d : Num h} (hd : 0 < d) (i : Num h) :
    spent hd i + fee hd i ≤ spent hd i.next := by
  change (i * (d * i.next * i.next.next) + 1 * (d * i.next)) * (d * i.next.next) ≤
    i.next * (d * i.next * (d * i.next * i.next.next))
  apply Budget.telescoping (d := d) (i := i)
  · exact le_of_eq (by ac_rfl)
  · rw [one_mul]

theorem spent_le {d : Num h} (hd : 0 < d) (i : Num h) :
    spent hd i ≤ (⟨1,d,hd⟩ : Q h) := by
  change i * d ≤ 1 * (d * i.next)
  rw [one_mul,mul_comm d]
  exact mul_le_mul_of_nonneg_right i.less_next.le hd.le

end Q
end
end IU822Internal.Fair
