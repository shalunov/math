import CutOrderLaws1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {x y z w : MagnitudeCut s} {A : M.obj}

instance (s : ScalarSystem M) : Lean.Grind.AddRightCancel (MagnitudeCut s) where
  add_right_cancel u v t h := by
    have k : t + u = t + v := by
      rw [Lean.Grind.Semiring.add_comm t u,Lean.Grind.Semiring.add_comm t v,h]
    exact val_unique (val_cancel_add t (k.symm ▸ val_refl _)) (val_cancel_add t (k ▸ val_refl _))

theorem add_supremum (m : CutSup M s.Q A z.obj) (sub : M.sub A s.R)
    (le : x ≤ y) (k : ∀ v : MagnitudeCut s, M.mem v.obj A → x + v ≤ y) : x + z ≤ y := by
  by_cases nz : z = 0
  · rw [nz,Lean.Grind.Semiring.add_zero]
    exact le
  have c := s.coeff
  have q := c.add.1
  have cy := (c.line _).mp y.valid
  have cx := (c.line _).mp x.valid
  have pos : z.obj ≠ s.Q := fun r => nz (MagnitudeCut.unique r)
  intro i hi
  obtain ⟨b,rfl⟩ := (q _).mp (cy.sub _ hi)
  obtain ⟨a,h,v⟩ := cy.round _ hi
  obtain ⟨t,u,g,p,l⟩ := factor_between h
  obtain ⟨α,β,γ,f',no,j,d⟩ := scaled_window q m.1 pos g
  obtain ⟨V,hv,n⟩ := m.approx q f' no (fun _ e => (c.line _).mp (sub _ e))
  have iv : Inflates M V z.obj t := by
    intro r w' o h'
    have e := (radius_le_total α r).resolve_right
      (fun e => n (((c.line _).mp (sub _ hv)).upper _ _ e h'))
    exact m.1.upper _ _ (j.monotone o (radius_self _) e) d
  have ix : Inflates M x.obj x.obj t := fun r w' o h' => cx.upper _ _
    ((Times.one _).monotone o g.1 (radius_self _)) h'
  have v1 := (ix.plus iv c.add x.valid (sub _ hv) x.valid z.valid) _ _ p
    (k ⟨V,sub _ hv⟩ hv _ v)
  exact ((c.line _).mp (x+z).valid).upper _ _ l.1 v1

theorem val_diff (le : x ≤ y) : ∃ t, x + t = y := by
  obtain ⟨B,b⟩ := M.cut s.R (push s.f (push x.obj (M.env y.obj)))
    (fun v => ∃ u, Mult M (v 1) (v 2) (v 0) u ∧ M.sub (v 3) u)
    (by unfold Mult; sets16410)
  change ∀ i, M.mem i B ↔ M.mem i s.R ∧ ∃ u, Mult M s.f x.obj i u ∧ M.sub y.obj u at b
  have sub : M.sub B s.R := fun _ h => ((b _).mp h).1
  have eq (v : MagnitudeCut s) : M.mem v.obj B ↔ x + v ≤ y := by
    rw [b,and_iff_right v.valid]
    constructor
    · rintro ⟨u,o,j⟩
      rw [← (s.coeff.add.read x.valid v.valid).mp o] at j
      exact j
    exact fun h => ⟨_,(s.coeff.add.read x.valid v.valid).mpr rfl,h⟩
  have upper (v : MagnitudeCut s) (h : M.mem v.obj B) : v ≤ y := by
    apply val_trans _ ((eq _).mp h)
    rw [Lean.Grind.Semiring.add_comm]
    exact val_left _ _
  obtain ⟨z,p⟩ := cut_sup s.coeff.add.1 ((s.coeff.line _).mp y.valid)
    (A := B) (fun _ h => (s.coeff.line _).mp (sub _ h))
    (fun i h => upper ⟨i,sub _ h⟩ h)
  let a : MagnitudeCut s := ⟨z,(s.coeff.line _).mpr p.1⟩
  refine ⟨a,val_unique (add_supremum p sub le (fun v h => (eq v).mp h)) ?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨d,ne,h⟩ := val_gap no
  rw [MagnitudeCut.add_assoc] at h
  exact val_increment a ne (val_unique (p.2.1 _ ((eq _).mpr h)) (val_left _ _))

end IU1796.History
