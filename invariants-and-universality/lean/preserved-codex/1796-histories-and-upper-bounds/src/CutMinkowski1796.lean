import CutConvexity1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {a b x y t u z : MagnitudeCut s} (o : Curve s)

theorem Curve.vanish (h : o.atCut t = o.atCut x + o.atCut y) (n : t = 0) : x = 0 ∧ y = 0 := by
  rw [n,o.zero] at h
  have l := val_left (o.atCut x) (o.atCut y)
  rw [← h] at l
  rw [Lean.Grind.Semiring.add_comm] at h
  have r := val_left (o.atCut y) (o.atCut x)
  rw [← h] at r
  exact ⟨Classical.byContradiction (fun v => o.positive v (val_unique l (val_zero _))),
    Classical.byContradiction (fun v => o.positive v (val_unique r (val_zero _)))⟩

theorem Curve.normalize (h : o.atCut t = o.atCut x + o.atCut y) :
    ∃ i j, t*i = x ∧ t*j = y ∧ o.atCut i + o.atCut j ≤ 1 := by
  by_cases n : t = 0
  · obtain ⟨rfl,rfl⟩ := o.vanish h n
    exact ⟨0,0,Lean.Grind.Semiring.mul_zero _,Lean.Grind.Semiring.mul_zero _,
      by rw [o.zero,Lean.Grind.Semiring.add_zero]; exact val_zero _⟩
  obtain ⟨i,rfl⟩ := val_solve n x
  obtain ⟨j,rfl⟩ := val_solve n y
  rw [o.mul,o.mul,← Lean.Grind.Semiring.left_distrib] at h
  refine ⟨i,j,rfl,rfl,val_cancel_mul (o.positive n) ?_⟩
  rw [← h,Lean.Grind.Semiring.mul_one]
  exact val_refl _

theorem Curve.minkowski (p : o.atCut t = o.atCut x + o.atCut y)
    (q : o.atCut u = o.atCut a + o.atCut b) :
    o.atCut (x+a) + o.atCut (y+b) ≤ o.atCut (t+u) := by
  obtain ⟨i,j,rfl,rfl,l⟩ := o.normalize p
  obtain ⟨r,w,rfl,rfl,k⟩ := o.normalize q
  by_cases n : t+u = 0
  · have v := val_unique (show t ≤ 0 from n ▸ val_left t u) (val_zero t)
    rw [v,Lean.Grind.Semiring.add_comm 0,Lean.Grind.Semiring.add_zero] at n
    rw [v,n,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.zero_mul,
      Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero,
      o.zero,Lean.Grind.Semiring.add_zero]
    exact val_refl _
  obtain ⟨α,e⟩ := val_solve n (t*i+u*r)
  obtain ⟨β,d⟩ := val_solve n (t*j+u*w)
  have upper := val_add (o.interpolate e) (o.interpolate d)
  have h : (t+u)*(o.atCut α+o.atCut β) ≤ (t+u)*1 := by
    rw [Lean.Grind.Semiring.left_distrib,Lean.Grind.Semiring.right_distrib t u 1]
    apply val_trans upper
    have mix : t*o.atCut i + u*o.atCut r + (t*o.atCut j + u*o.atCut w) =
        t*(o.atCut i + o.atCut j) + u*(o.atCut r + o.atCut w) := by grind
    rw [mix]
    exact val_add (val_mul t l) (val_mul u k)
  have g := val_mul (o.atCut (t+u)) (val_cancel_mul n h)
  rw [← e,← d,o.mul,o.mul,← Lean.Grind.Semiring.left_distrib]
  rw [Lean.Grind.Semiring.mul_one] at g
  exact g

end IU1796.History
