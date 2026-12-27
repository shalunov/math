import GridAlgebra1796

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

theorem grid_unique (p : Top.Pointwise H P)
    (u : PowerData M M.K H.carrier H.mul H.id H.inv A m e j) :
    A = P.carrier ∧ m = P.mul ∧ e = P.id ∧ j = P.inv := by
  obtain ⟨r,k,g,n,l,D,w,t,f⟩ := u
  obtain rfl := M.laws.ext A P.carrier (fun x => (r x).trans (p.carrier _).symm)
  refine ⟨rfl,?_,?_,?_⟩
  · obtain ⟨B,b,z⟩ := P.binary
    obtain rfl := M.laws.ext B D (fun x => (b x).trans (w x).symm)
    apply map_unique t z
    intro a ha
    apply map_unique ((r _).mp (t.2 _ ha).1) ((r _).mp (z.2 _ ha).1)
    obtain ⟨x,y,hx,hy,rfl⟩ := (b _).mp ha
    intro i hi
    obtain ⟨c,hc,h⟩ := f x y _ ⟨_,rfl,(t.2 _ ha).2⟩ _ _ _
      (((r _).mp hx).2 _ hi).2 (((r _).mp hy).2 _ hi).2
    exact (map_at ((r _).mp (t.2 _ ha).1) hc).trans
      (((mult_iff H (p.ev hx hi) (p.ev hy hi)).mp h).symm.trans (p.mul _ _ hx hy _ hi).symm)
  · exact map_unique ((r _).mp k) ((r _).mp P.unit_mem)
      (fun i hi => (map_at ((r _).mp k) (g _ hi)).trans (p.unit i hi).symm)
  apply map_unique n P.unary
  intro x hx
  apply map_unique ((r _).mp (n.2 _ hx).1) ((r _).mp (inverse_mem P hx))
  intro i hi
  obtain ⟨b,hb,h⟩ := l _ _ (n.2 _ hx).2 _ _ (((r _).mp hx).2 _ hi).2
  exact (map_at ((r _).mp (n.2 _ hx).1) hb).trans
    ((map_at H.unary h).symm.trans (p.inv _ hx _ hi).symm)

end IU1796.History
