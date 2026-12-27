import PositiveScalars1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {x y z w : MagnitudeCut s}

instance (s : ScalarSystem M) : LE (MagnitudeCut s) := ⟨fun x y => M.sub y.obj x.obj⟩

theorem val_refl (x : MagnitudeCut s) : x ≤ x := fun _ h => h

theorem val_trans (h : x ≤ y) (k : y ≤ z) : x ≤ z := fun _ i => h _ (k _ i)

theorem val_unique (h : x ≤ y) (k : y ≤ x) : x = y :=
  MagnitudeCut.unique (M.laws.ext _ _ (fun _ => ⟨k _,h _⟩))

theorem val_compare (a b : MagnitudeCut s) : a ≤ b ∨ b ≤ a :=
  cut_order s.coeff.add.1 ((s.coeff.line _).mp a.valid) ((s.coeff.line _).mp b.valid)

theorem val_zero (x : MagnitudeCut s) : 0 ≤ x := ((s.coeff.line _).mp x.valid).sub

theorem val_nonzero (s : ScalarSystem M) : (1 : MagnitudeCut s) ≠ 0 := by
  intro e
  have h := congrArg MagnitudeCut.obj e
  rw [MagnitudeCut.one_obj] at h
  exact ((s.coeff.test (unitRadius M)).mp (h.symm ▸ s.coeff.add.1.has _)).2 (radius_self _)

theorem val_gap (no : ¬y ≤ x) : ∃ t, t ≠ 0 ∧ x + t ≤ y := by
  obtain ⟨t,k,n,h⟩ := s.coeff.add.add_gap s.coeff.line x.valid y.valid no
  exact ⟨⟨t,k⟩,fun e => n (congrArg MagnitudeCut.obj e),h⟩

theorem val_add (h : x ≤ y) (k : z ≤ w) : x + z ≤ y + w :=
  s.coeff.add.add_le s.coeff.line y.valid w.valid x.valid z.valid h k

theorem val_mul (z : MagnitudeCut s) (h : x ≤ y) : z * x ≤ z * y :=
  s.coeff.times.times_le s.coeff.line z.valid y.valid x.valid h

theorem val_right (z : MagnitudeCut s) (h : x ≤ y) : x * z ≤ y * z := by
  rw [MagnitudeCut.mul_comm x, MagnitudeCut.mul_comm y]
  exact val_mul z h

theorem val_mul_both (h : x ≤ y) (k : z ≤ w) : x * z ≤ y * w :=
  val_trans (val_mul x k) (val_right w h)

theorem val_left (x y : MagnitudeCut s) : x ≤ x + y := by
  have q : x + 0 = x := by grind
  exact val_trans (show x ≤ x + 0 by rw [q]; exact val_refl _) (val_add (val_refl x) (val_zero y))

theorem val_inverse (nx : x ≠ 0) : ∃ y, y * x = 1 := by
  have n : x.obj ≠ s.Q := fun e => nx (MagnitudeCut.unique e)
  obtain ⟨b,hb,e⟩ := s.coeff.inverse x.valid n
  exact ⟨⟨b,hb⟩,MagnitudeCut.unique (e.trans (MagnitudeCut.one_obj _).symm)⟩

theorem val_cancel_mul (nz : z ≠ 0) (h : z * x ≤ z * y) : x ≤ y := by
  obtain ⟨v,q⟩ := val_inverse nz
  have k := val_mul v h
  rw [← MagnitudeCut.mul_assoc, ← MagnitudeCut.mul_assoc, q, MagnitudeCut.one_mul,
    MagnitudeCut.one_mul] at k
  exact k

theorem val_nonvanish (nx : x ≠ 0) (ny : y ≠ 0) : x * y ≠ 0 := by
  intro e
  apply ny
  apply val_unique _ (val_zero _)
  apply val_cancel_mul nx
  rw [e,show x * 0 = 0 by grind]
  exact val_refl _

theorem val_increment (x : MagnitudeCut s) (ny : y ≠ 0) : x + y ≠ x := by
  intro h
  by_cases e : x = 0
  · rw [e,show 0 + y = y from MagnitudeCut.unique (s.coeff.add.add_zero_left s.coeff.line y.valid)] at h
    exact ny h
  obtain ⟨u,q⟩ := val_inverse e
  have nu : u ≠ 0 := by
    intro eq
    rw [eq,show 0 * x = 0 by grind] at q
    exact val_nonzero _ q.symm
  have k : 1 + u * y = 1 := by
    calc
      _ = u * (x + y) := by rw [← q]; grind
      _ = 1 := by rw [h,q]
  have n : (u * y).obj ≠ s.Q := fun eq => val_nonvanish nu ny (MagnitudeCut.unique eq)
  apply s.coeff.unit_gap (u * y).valid n
  rw [← MagnitudeCut.one_obj]
  exact congrArg MagnitudeCut.obj k

theorem val_cancel_add (x : MagnitudeCut s) (h : x + y ≤ x + z) : y ≤ z := by
  apply Classical.byContradiction
  intro no
  obtain ⟨u,k,g⟩ := val_gap no
  apply val_increment (x + z) k
  apply val_unique _ (val_left _ _)
  rw [MagnitudeCut.add_assoc]
  exact val_trans (val_add (val_refl x) g) h

end IU1796.History
