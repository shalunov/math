import GroupCardinals1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {G H : GroupCode M} {x y z p q n m i j a b D L F K : M.obj}

/-- Natural powers, indexed by all of the model's own omega. -/
structure Powers (G : GroupCode M) (x F : M.obj) : Prop where
  base : M.mem x G.carrier
  map : M.Map F M.omega G.carrier
  zero : M.app F M.empty = G.id
  step : ∀ i, M.mem i M.omega → M.app F (M.succ i) = G.prod (M.app F i) x

def Killed (G : GroupCode M) (p : M.obj) :=
  ∀ x, M.mem x G.carrier → ∃ F, Powers G x F ∧ M.app F p = G.id

theorem powers (G : GroupCode M) (hx : M.mem x G.carrier) : ∃ F, Powers G x F := by
  obtain ⟨R,r⟩ := M.relate G.carrier G.carrier (push G.mul (M.env x))
    (fun w => Ground.Mult M (w 2) (w 0) (w 3) (w 1)) (by unfold Ground.Mult; sets16410)
  change M.Rel G.carrier G.carrier R (fun a b => Ground.Mult M G.mul a x b) at r
  obtain ⟨f,u,k⟩ := ZFCModel.select r (fun _ ha => ⟨_,product_mem G ha hx,
    (mult_iff G ha hx).mpr rfl⟩)
  obtain ⟨v,m,l⟩ := M.iterate u G.unit_mem
  exact ⟨v,hx,m,map_at m l.1,fun i hi => (M.run_eval u m l i hi).trans
    ((mult_iff G (m.2 _ hi).1 hx).mp (k _ (m.2 _ hi).1)).symm⟩

theorem Powers.mem (u : Powers G x F) (hi : M.mem i M.omega) : M.mem (M.app F i) G.carrier :=
  (u.map.2 _ hi).1

theorem Powers.first (u : Powers G x F) : M.app F M.one = x := by
  rw [show M.one = M.succ M.empty from rfl,u.step _ M.laws.infinity.1.1,u.zero]
  exact (G.unit_law _ u.base).1

theorem group_assoc (G : GroupCode M) (hx : M.mem x G.carrier) (hy : M.mem y G.carrier)
    (hz : M.mem z G.carrier) : G.prod (G.prod x y) z = G.prod x (G.prod y z) :=
  G.assoc _ _ _ hx hy hz

theorem drop_inverse (G : GroupCode M) (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    G.prod (G.prod x y) (G.inverse y) = x := by
  rw [group_assoc G hx hy (inverse_mem G hy),
    show G.prod y (G.inverse y) = G.id from (G.inv_law _ hy).2]
  exact (G.unit_law _ hx).2

theorem Powers.comm (u : Powers G x F) (hy : M.mem y G.carrier)
    (eq : G.prod x y = G.prod y x) :
    ∀ i, M.mem i M.omega → G.prod (M.app F i) y = G.prod y (M.app F i) := by
  let test (i : M.obj) := ∀ w v, M.atPair F i w → Ground.Mult M G.mul w y v →
    Ground.Mult M G.mul y w v
  have read (i) (hi : M.mem i M.omega) :
      test i ↔ G.prod (M.app F i) y = G.prod y (M.app F i) := by
    refine ⟨fun h => ((mult_iff G hy (u.mem hi)).mp (h _ _ (u.map.2 _ hi).2
      ((mult_iff G (u.mem hi) hy).mpr rfl))).symm,?_⟩
    intro h w v a g
    obtain rfl := map_at u.map a
    exact (mult_iff G hy (u.mem hi)).mpr (h.symm.trans ((mult_iff G (u.mem hi) hy).mp g))
  have all : ∀ i, M.mem i M.omega → test i := by
    refine M.induct (push F (push G.mul (M.env y)))
      (fun r => ∀ w v, M.atPair (r 1) (r 0) w → Ground.Mult M (r 2) w (r 3) v →
        Ground.Mult M (r 2) (r 3) w v) (by unfold Ground.Mult; sets16410) ?_ ?_
    · apply (read _ M.laws.infinity.1.1).mpr
      rw [u.zero]
      exact (G.unit_law _ hy).1.trans (G.unit_law _ hy).2.symm
    intro i hi h
    apply (read _ (M.laws.infinity.1.2 _ hi)).mpr
    rw [u.step _ hi,group_assoc G (u.mem hi) u.base hy,eq,
      ← group_assoc G (u.mem hi) hy u.base,(read _ hi).mp h,group_assoc G hy (u.mem hi) u.base]
  exact fun _ hi => (read _ hi).mp (all _ hi)

end IU1796.Lower
