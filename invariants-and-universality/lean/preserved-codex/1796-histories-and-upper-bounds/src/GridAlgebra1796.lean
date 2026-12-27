import PowerReceiver1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

open IU16411.Top
variable (H P : GroupCode M) {A m e j : M.obj}

def PowerData (M : ZFCModel.{0}) (k X n u v A m e j : M.obj) :=
  (∀ x, M.mem x A ↔ M.Map x k X) ∧ M.mem e A ∧ (∀ i, M.mem i k → M.atPair e i u) ∧
  M.Map j A A ∧ (∀ x y, M.atPair j x y → CoInv M v x y) ∧
  ∃ D, M.Product A A D ∧ M.Map m D A ∧
    ∀ x y z, Ground.Mult M m x y z → CoProd M n x y z

theorem dPowerData (M : ZFCModel.{0}) (k X n u v A m e j : Nat) :
    M.D (fun s => PowerData M (s k) (s X) (s n) (s u) (s v) (s A) (s m) (s e) (s j)) := by
  unfold PowerData CoInv CoProd Ground.Mult IU16411.Mult
  sets16410

theorem grid_algebra (p : Top.Pointwise H P) :
    PowerData M M.K H.carrier H.mul H.id H.inv P.carrier P.mul P.id P.inv := by
  obtain ⟨D,w,n⟩ := P.binary
  refine ⟨p.carrier,P.unit_mem,?_,P.unary,?_,D,w,n,?_⟩
  · intro i hi
    rw [← p.unit _ hi]
    exact (((p.carrier _).mp P.unit_mem).2 _ hi).2
  · intro x y a i z l
    have hx := (pair_domain P.unary a).1
    have hi := (pair_domain ((p.carrier _).mp hx) l).1
    obtain rfl := (show P.inverse x = y from map_at P.unary a)
    obtain rfl := map_at ((p.carrier _).mp hx) l
    refine ⟨_,(((p.carrier _).mp (inverse_mem P hx)).2 _ hi).2,?_⟩
    rw [p.inv _ hx _ hi]
    exact (H.unary.2 _ (p.ev hx hi)).2
  intro x y z a i u v b c
  obtain ⟨_,rfl,l⟩ := a
  obtain ⟨x',y',hx,hy,h⟩ := (w _).mp (pair_domain n l).1
  obtain ⟨rfl,rfl⟩ := ordered_inj h
  have hi := (pair_domain ((p.carrier _).mp hx) b).1
  obtain rfl := (show P.prod x y = z from map_at n l)
  obtain rfl := map_at ((p.carrier _).mp hx) b
  obtain rfl := map_at ((p.carrier _).mp hy) c
  refine ⟨_,(((p.carrier _).mp (product_mem P hx hy)).2 _ hi).2,?_⟩
  rw [p.mul _ _ hx hy _ hi]
  exact (mult_iff H (p.ev hx hi) (p.ev hy hi)).mpr rfl

end IU1796.History
