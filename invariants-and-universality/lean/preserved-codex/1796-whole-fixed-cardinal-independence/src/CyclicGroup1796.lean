import CyclicCarrier1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {G H : GroupCode M} {x y z p q n m i j a b D L F K : M.obj}

theorem CycleSet.inv (u : CycleSet G x F p D) (hy : M.mem y D) :
    M.mem (G.inverse y) D := by
  have ix : M.mem (G.inverse x) D := by
    obtain ⟨i,hi,k⟩ := (M.pred _ u.period.nat).resolve_left u.period.nz
    have hi' : M.mem i p := k.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
    have m := u.period.toPowers.mem hi
    have w := u.period.ret
    rw [k,u.period.step _ hi] at w
    apply (u.range _).mpr
    refine ⟨i,hi',?_⟩
    rw [← drop_inverse G m u.period.base,w]
    exact (G.unit_law _ (inverse_mem G u.period.base)).1
  obtain ⟨A,t⟩ := M.cut G.carrier (push G.inv (M.env D))
    (fun z => ∃ b, M.atPair (z 1) (z 0) b ∧ M.mem b (z 2)) (by sets16410)
  change ∀ a, M.mem a A ↔ M.mem a G.carrier ∧ ∃ b, M.atPair G.inv a b ∧ M.mem b D at t
  have read (a) (ha : M.mem a G.carrier) : M.mem a A ↔ M.mem (G.inverse a) D := by
    rw [t,and_iff_right ha]
    exact ⟨fun ⟨w,h,b⟩ => (show G.inverse a = w from map_at G.unary h).symm ▸ b,
      fun h => ⟨_,(G.unary.2 _ ha).2,h⟩⟩
  have init := (read _ G.unit_mem).mpr (by rw [inverse_identity]; exact u.unit)
  have step (a) (ha : M.mem a G.carrier) (ka : M.mem a A) : M.mem (G.prod a x) A := by
    apply (read _ (product_mem G ha u.period.base)).mpr
    rw [inverse_product G ha u.period.base]
    exact u.mul ix ((read _ ha).mp ka)
  obtain ⟨i,hi,rfl⟩ := (u.range _).mp hy
  exact (read _ (u.sub _ hy)).mp (u.period.orbit init step _ (M.omega_ord.1 _ u.period.nat _ hi))

def GeneratedCycle (H : GroupCode M) (p : M.obj) :=
  ∃ x F, x ≠ H.id ∧ Powers H x F ∧ M.app F p = H.id ∧ M.InjOn F p ∧ M.Onto F p H.carrier

theorem CycleSet.group (u : CycleSet G x F p D) :
    ∃ H : GroupCode M, H.carrier = D ∧ Restriction G H ∧ GeneratedCycle H p ∧ Abelian H := by
  have h : DenseHull.HullSet G M.empty D :=
    ⟨u.sub,u.unit,fun _ _ a b => u.mul a (u.inv b),
      fun _ _ a => (M.laws.empty_spec _ a).elim⟩
  obtain ⟨H,e,r⟩ := hull_group G h
  have gen : M.mem x H.carrier := by
    rw [e]
    exact (u.range _).mpr ⟨_,u.period.prime.2.1,u.period.first⟩
  have range (i) (hi : M.mem i M.omega) : M.mem (M.app F i) H.carrier := by
    rw [e]
    exact u.period.orbit u.unit (fun _ _ t => u.next t) _ hi
  have w : Powers H x F := ⟨gen,⟨u.period.map.1,fun _ hi => ⟨range _ hi,(u.period.map.2 _ hi).2⟩⟩,
    u.period.zero.trans r.unit.symm,fun i hi => (u.period.step _ hi).trans (r.prod _ _ (range _ hi) gen).symm⟩
  refine ⟨H,e,r,⟨x,F,fun a => u.period.ne (a.trans r.unit),w,u.period.ret.trans r.unit.symm,
    u.period.injective,fun y hy => (u.range _).mp (e ▸ hy)⟩,?_⟩
  intro a b ha hb
  obtain ⟨i,hi,rfl⟩ := (u.range _).mp (e ▸ ha)
  obtain ⟨j,hj,rfl⟩ := (u.range _).mp (e ▸ hb)
  have d := M.omega_ord.1 _ u.period.nat
  exact w.comm (range _ (d _ hj)) (w.comm gen rfl _ (d _ hj)).symm _ (d _ hi)

end IU1796.Lower
