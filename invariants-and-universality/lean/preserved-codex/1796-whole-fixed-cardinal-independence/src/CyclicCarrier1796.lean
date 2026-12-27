import ExponentLaws1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {G H : GroupCode M} {x y z p q n m i j a b D L F K : M.obj}

theorem Powers.orbit (h : Powers G x F) (init : M.mem G.id D)
    (step : ∀ y, M.mem y G.carrier → M.mem y D → M.mem (G.prod y x) D) :
    ∀ i, M.mem i M.omega → M.mem (M.app F i) D := by
  have all : ∀ i, M.mem i M.omega → ∀ y, M.atPair F i y → M.mem y D := by
    refine M.induct (push F (M.env D))
      (fun t => ∀ y, M.atPair (t 1) (t 0) y → M.mem y (t 2)) (by sets16410) ?_ ?_
    · intro y k
      exact ((map_at h.map k).symm.trans h.zero).symm ▸ init
    intro i hi w y k
    have m := step _ (h.mem hi) (w _ (h.map.2 _ hi).2)
    exact ((h.step i hi).symm.trans (map_at h.map k)) ▸ m
  exact fun _ hi => all _ hi _ (h.map.2 _ hi).2

structure CycleSet (G : GroupCode M) (x F p D : M.obj) : Prop where
  period : FirstReturn G x F p
  range : ∀ y, M.mem y D ↔ ∃ i, M.mem i p ∧ M.app F i = y

theorem cycle_set (u : FirstReturn G x F p) : ∃ D, CycleSet G x F p D := by
  obtain ⟨f,m,k⟩ := restrict_graph u.map (M.omega_ord.1 _ u.nat)
    (fun _ hi => u.toPowers.mem (M.omega_ord.1 _ u.nat _ hi))
  obtain ⟨D,_,r⟩ := range_map m
  refine ⟨D,u,?_⟩
  intro y
  rw [r]
  exact ⟨fun ⟨i,hi,e⟩ => ⟨_,hi,(k _ hi).symm.trans e⟩,fun ⟨i,hi,e⟩ => ⟨_,hi,(k _ hi).trans e⟩⟩

theorem CycleSet.sub (u : CycleSet G x F p D) : M.sub D G.carrier := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := (u.range _).mp hy
  exact u.period.toPowers.mem (M.omega_ord.1 _ u.period.nat _ hi)

theorem CycleSet.unit (u : CycleSet G x F p D) : M.mem G.id D :=
  (u.range _).mpr ⟨_,nat_pos u.period.nat u.period.nz,u.period.zero⟩

theorem CycleSet.next (u : CycleSet G x F p D) (hy : M.mem y D) : M.mem (G.prod y x) D := by
  obtain ⟨i,hi,rfl⟩ := (u.range _).mp hy
  obtain ⟨j,k,v,_⟩ := (u.period.couple u.period.toPowers u.period.ret).step _ hi
  exact (u.range _).mpr ⟨_,k,v⟩

theorem CycleSet.mul (u : CycleSet G x F p D) (hy : M.mem y D) (hz : M.mem z D) :
    M.mem (G.prod y z) D := by
  obtain ⟨A,t⟩ := M.cut G.carrier (push y (push D (M.env G.mul)))
    (fun s => ∃ b, Ground.Mult M (s 3) (s 1) (s 0) b ∧ M.mem b (s 2))
    (by unfold Ground.Mult; sets16410)
  change ∀ a, M.mem a A ↔ M.mem a G.carrier ∧ ∃ b, Ground.Mult M G.mul y a b ∧ M.mem b D at t
  have read (a) (ha : M.mem a G.carrier) : M.mem a A ↔ M.mem (G.prod y a) D := by
    rw [t,and_iff_right ha]
    exact ⟨fun ⟨_,h,b⟩ => ((mult_iff G (u.sub _ hy) ha).mp h).symm ▸ b,
      fun h => ⟨_,(mult_iff G (u.sub _ hy) ha).mpr rfl,h⟩⟩
  have base := (read _ G.unit_mem).mpr (show M.mem (G.prod y G.id) D by
    rw [GroupCode.prod,(G.unit_law _ (u.sub _ hy)).2]; exact hy)
  have step (a) (ha : M.mem a G.carrier) (ka : M.mem a A) : M.mem (G.prod a x) A := by
    apply (read _ (product_mem G ha u.period.base)).mpr
    rw [← group_assoc G (u.sub _ hy) ha u.period.base]
    exact u.next ((read _ ha).mp ka)
  obtain ⟨i,hi,rfl⟩ := (u.range _).mp hz
  exact (read _ (u.sub _ hz)).mp (u.period.orbit base step _ (M.omega_ord.1 _ u.period.nat _ hi))

end IU1796.Lower
