import EnergyTriangle1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {o : Curve s} {W B D i : M.obj}
variable {a b : MagnitudeCut s} {x : Vec s W}

theorem indicator (s : ScalarSystem M) (W : M.obj) (h : FiniteSet M D) (a : MagnitudeCut s) :
    ∃ w : Vec s W, ∀ i hi, (M.mem i D → w.get i hi = a) ∧
      (¬M.mem i D → w.get i hi = 0) := by
  obtain ⟨r,k⟩ := M.relate W s.R (push D (push a.obj (M.env s.Q)))
    (fun u => (M.mem (u 0) (u 2) → u 1 = u 3) ∧ (¬M.mem (u 0) (u 2) → u 1 = u 4))
    (by sets16410)
  change M.Rel W s.R r (fun i z => (M.mem i D → z = a.obj) ∧ (¬M.mem i D → z = s.Q)) at k
  obtain ⟨w,m,e⟩ := ZFCModel.select k (fun i _ => by
    by_cases p : M.mem i D
    · exact ⟨_,a.valid,fun _ => rfl,fun f => (f p).elim⟩
    exact ⟨_,s.coeff.zero,fun f => (p f).elim,fun _ => rfl⟩)
  exact ⟨⟨w,m,_,h,fun _ hi => (e _ hi).2⟩,fun _ hi =>
    ⟨fun t => MagnitudeCut.unique ((e _ hi).1 t),fun t => MagnitudeCut.unique ((e _ hi).2 t)⟩⟩

theorem single_finite (M : ZFCModel.{0}) (i : M.obj) : FiniteSet M (M.singleton i) :=
  finite_of_le (single_bound (empty_one M)) (M.laws.infinity.1.2 _ M.laws.infinity.1.1)

theorem entry_le (x : Vec s W) (i) (hi : M.mem i W) : x.get i hi ≤ x.sum := by
  obtain ⟨u,p⟩ := indicator s W (single_finite M i) (x.get i hi)
  have k : u.sum = x.get i hi := by
    rw [u.delta_sum hi (fun j hj n => (p _ hj).2 (fun m => n ((singleton_read _ _ _).mp m)))]
    exact (p _ hi).1 ((singleton_read _ _ _).mpr rfl)
  rw [← k]
  apply Vec.sum_mono
  intro j hj
  by_cases e : j = i
  · subst j
    rw [(p _ hi).1 ((singleton_read _ _ _).mpr rfl)]
    exact val_refl _
  rw [(p _ hj).2 (fun m => e ((singleton_read _ _ _).mp m))]
  exact val_zero _

theorem indicator_price (o : Curve s) (h : FiniteSet M D)
    (hits : ∀ y : Vec s W, Thin B y → ∀ i j hi hj, M.mem i D → M.mem j D →
      y.get i hi ≠ 0 → y.get j hj ≠ 0 → i = j) :
    ∃ w : Vec s W, Price o B w 1 ∧
      ∀ i hi, (M.mem i D → w.get i hi = 1) ∧ (¬M.mem i D → w.get i hi = 0) := by
  obtain ⟨w,k⟩ := indicator s W h 1
  refine ⟨_,?_,k⟩
  intro y q
  obtain ⟨z,v,l⟩ := score_read y w
  rw [← v]
  by_cases e : ∃ i hi, M.mem i D ∧ y.get i hi ≠ 0
  · obtain ⟨i,hi,id',n⟩ := e
    have t (j) (hj : M.mem j W) (ne : j ≠ i) : z.get j hj = 0 := by
      rw [l _ hj]
      by_cases u : M.mem j D
      · have a : y.get j hj = 0 := byContradiction fun t => ne (hits y q j i hj hi u id' t n)
        rw [a,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero]
      rw [(k j hj).2 u,Lean.Grind.Semiring.zero_mul]
    rw [z.delta_sum hi t,l _ hi,(k i hi).1 id',MagnitudeCut.one_mul]
    obtain ⟨r,rh,g⟩ := moment_read o y
    have p := entry_le r _ hi
    rw [g _ hi,rh] at p
    exact val_trans (quadratic_cost o _) (val_add (val_refl _) p)
  have t : z.sum = 0 := by
    apply z.sum_zero
    intro i hi
    rw [l _ hi]
    by_cases u : M.mem i D
    · have j : y.get i hi = 0 := byContradiction fun n => e ⟨i,hi,u,n⟩
      rw [j,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero]
    rw [(k _ hi).2 u,Lean.Grind.Semiring.zero_mul]
  rw [t]
  exact val_zero _

theorem Bound.definite (h : Bound o B x 0) (i) (hi : M.mem i W) : x.get i hi = 0 := by
  obtain ⟨u,q,v⟩ := indicator_price o (W := W) (B := B) (single_finite M i)
    (fun _ _ _ _ _ _ j k _ _ => ((singleton_read _ _ _).mp j).trans ((singleton_read _ _ _).mp k).symm)
  apply byContradiction
  intro ne
  obtain ⟨z,f⟩ := val_solve ne (1+1)
  obtain ⟨y,e⟩ := x.stretch z
  have d := h.scale _ e
  rw [Lean.Grind.Semiring.mul_zero] at d
  obtain ⟨A,b,g⟩ := score_read y u
  have r := val_trans (entry_le A _ hi) (show A.sum ≤ 1+0 by rw [b]; exact d _ _ q)
  rw [g _ hi,(v _ hi).1 ((singleton_read _ _ _).mpr rfl),MagnitudeCut.one_mul,
    e _ hi,MagnitudeCut.mul_comm z,f,Lean.Grind.Semiring.add_zero] at r
  have l := val_mul (1+1) (val_left (1 : MagnitudeCut s) 1)
  rw [Lean.Grind.Semiring.mul_one] at l
  exact val_nonzero s (val_unique (val_cancel_add 1 (by
    rw [Lean.Grind.Semiring.add_zero]; exact val_trans l r)) (val_zero _))

end IU1796.Lower
