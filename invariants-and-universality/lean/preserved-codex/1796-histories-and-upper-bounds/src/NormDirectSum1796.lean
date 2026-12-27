import NormRowOperations1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f g w P a Z : M.obj}

theorem norm_direct_sum (r : Records M Q R f g w P a Z) :
    ∃ D : GroupCode M, Restricted D M.K Z ∧ Abelian D := by
  obtain ⟨A,s⟩ := r.sections
  obtain ⟨B,d⟩ := M.cartesian A A
  obtain ⟨_,c⟩ := M.relate B A (M.env Z)
    (fun v => ∃ x y, v 0 = M.ordered x y ∧ SumRows M x y (v 1))
    (by unfold SumRows Plus Components Mult; sets16410)
  obtain ⟨m,hm,b⟩ := ZFCModel.select c (fun i hi => by
    obtain ⟨x,y,hx,hy,rfl⟩ := (d _).mp hi
    obtain ⟨z,hz,l⟩ := r.add s hx hy
    exact ⟨z,hz,x,y,rfl,l⟩)
  obtain ⟨_,k⟩ := M.relate A A (M.env Z) (fun v => InvRows M (v 0) (v 1))
    (by unfold InvRows Minus Components; sets16410)
  obtain ⟨v,hv,o⟩ := ZFCModel.select k (fun _ => r.neg s)
  obtain ⟨e,he,zero⟩ := r.unit s
  have prod {x y} (hx : M.mem x A) (hy : M.mem y A) : M.mem (M.productAt m x y) A :=
    (hm.2 _ (prod_hit d hx hy)).1
  have ev {x} (hx : M.mem x A) {J : GroupCode M} {i} (h : M.mem (diagram J i) Z) :=
    ((s _).mp hx).2.1 _ _ h
  have read {x z} (hx : M.mem x A) (h : M.mem z Z) := (((s _).mp hx).1.2 _ h).2
  have sum (x y) (hx : M.mem x A) (hy : M.mem y A) (J : GroupCode M) i
      (h : M.mem (diagram J i) Z) :
      M.app (M.productAt m x y) (diagram J i) =
        J.prod (M.app x (diagram J i)) (M.app y (diagram J i)) := by
    obtain ⟨_,_,u,t⟩ := b _ (prod_hit d hx hy)
    obtain ⟨rfl,rfl⟩ := ordered_inj u
    exact ((plus_iff J (ev hx h) (ev hy h)).mp
      (t _ _ _ _ (read hx h) (read hy h) (read (prod hx hy) h))).symm
  have neg (x) (hx : M.mem x A) (J : GroupCode M) i (h : M.mem (diagram J i) Z) :
      M.app (M.app v x) (diagram J i) = J.inverse (M.app x (diagram J i)) :=
    ((minus_iff J (ev hx h)).mp (o x hx _ _ _ (read hx h) (read (hv.2 _ hx).1 h))).symm
  have comm (x y) (hx : M.mem x A) (hy : M.mem y A) :
      M.productAt m x y = M.productAt m y x := by
    apply r.ext s (prod hx hy) (prod hy hx)
    intro J i h
    obtain ⟨_,_,_,_,n,_⟩ := r.parts J h
    rw [sum _ _ hx hy _ _ h,sum _ _ hy hx _ _ h,n.abelian _ _ (ev hx h) (ev hy h)]
  refine ⟨⟨A,m,e,v,he,⟨B,d,hm⟩,hv,?_,?_,?_⟩,⟨s,zero,sum,neg⟩,comm⟩
  · intro x y z hx hy hz
    apply r.ext s (prod (prod hx hy) hz) (prod hx (prod hy hz))
    intro J i h
    rw [sum _ _ (prod hx hy) hz _ _ h,sum _ _ hx (prod hy hz) _ _ h,
      sum _ _ hx hy _ _ h,sum _ _ hy hz _ _ h]
    exact J.assoc _ _ _ (ev hx h) (ev hy h) (ev hz h)
  · intro x hx
    suffices k : M.productAt m e x = x from ⟨k,(comm _ _ hx he).trans k⟩
    apply r.ext s (prod he hx) hx
    intro J i h
    rw [sum _ _ he hx _ _ h,zero _ _ h]
    exact (J.unit_law _ (ev hx h)).1
  · intro x hx
    have j := (hv.2 _ hx).1
    suffices k : M.productAt m (M.app v x) x = e from ⟨k,(comm _ _ hx j).trans k⟩
    apply r.ext s (prod j hx) he
    intro J i h
    rw [sum _ _ j hx _ _ h,neg _ hx _ _ h,zero _ _ h]
    exact (J.inv_law _ (ev hx h)).1

end IU1796.History
