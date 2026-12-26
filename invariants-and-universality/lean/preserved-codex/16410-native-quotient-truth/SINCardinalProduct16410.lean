import SINRadius16410

/-! Exact operations on the original model's Cartesian cardinal codes.
These are general and are used to rescale the actual numerator blocks
of a weighted word without replacing the model's cardinals. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4300000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

theorem product_atMost {A B C D P Q : M.obj} (hp : M.Product A B P) (hq : M.Product C D Q)
    (left : M.AtMost A C) (right : M.AtMost B D) : M.AtMost P Q := by
  obtain ⟨f,fm,fi⟩ := left
  obtain ⟨g,gm,gi⟩ := right
  obtain ⟨r,hr⟩ := M.relate P Q (push f (M.env g))
    (fun s => ∃ x y a b, s 0 = M.ordered x y ∧ s 1 = M.ordered a b ∧
      M.atPair (s 2) x a ∧ M.atPair (s 3) y b) (by sets16410)
  change M.Rel P Q r (fun p q => ∃ x y a b, p = M.ordered x y ∧ q = M.ordered a b ∧
    M.atPair f x a ∧ M.atPair g y b) at hr
  refine disjoint_codes hr (fun x hx => ?_) ?_
  · obtain ⟨a,b,ha,hb,rfl⟩ := (hp x).mp hx
    exact ⟨_,(hq _).mpr ⟨_,_,(fm.2 a ha).1,(gm.2 b hb).1,rfl⟩,
      a,b,_,_,rfl,rfl,(fm.2 a ha).2,(gm.2 b hb).2⟩
  · rintro _ _ q _ _ _ ⟨x,y,a,b,rfl,qab,fx,gy⟩ ⟨u,v,c,d,rfl,qcd,fu,gv⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (qab.symm.trans qcd)
    have ex := fi x u (pair_domain fm fx).1 (pair_domain fm fu).1 ((map_at fm fx).trans (map_at fm fu).symm)
    have ey := gi y v (pair_domain gm gy).1 (pair_domain gm gv).1 ((map_at gm gy).trans (map_at gm gv).symm)
    rw [ex,ey]

theorem product_equinum {A B C D P Q : M.obj} (hp : M.Product A B P) (hq : M.Product C D Q)
    (left : M.Equinum A C) (right : M.Equinum B D) : M.Equinum P Q :=
  antisymm (product_atMost hp hq (small_of_equinum left) (small_of_equinum right))
    (product_atMost hq hp (sym_bound left) (sym_bound right))

/-- The literal exchange ((a,b),c) ↔ ((a,c),b). -/
theorem product_exchange_middle {A B C AB AC P Q : M.obj}
    (ab : M.Product A B AB) (ac : M.Product A C AC) (p : M.Product AB C P) (q : M.Product AC B Q) :
    M.Equinum P Q := by
  let X (x y : M.obj) := ∃ a b c u v, u = M.ordered a b ∧ v = M.ordered a c ∧
    x = M.ordered u c ∧ y = M.ordered v b
  have side (A B C AB AC P Q : M.obj) (ab : M.Product A B AB) (ac : M.Product A C AC)
      (p : M.Product AB C P) (q : M.Product AC B Q) : M.AtMost P Q := by
    obtain ⟨r,hr⟩ := M.relate P Q (M.env A)
      (fun s => ∃ a b c u v, u = M.ordered a b ∧ v = M.ordered a c ∧
        s 0 = M.ordered u c ∧ s 1 = M.ordered v b) (by sets16410)
    change M.Rel P Q r X at hr
    refine disjoint_codes hr (fun x hx => ?_) ?_
    · obtain ⟨u,c,hu,hc,rfl⟩ := (p x).mp hx
      obtain ⟨a,b,ha,hb,rfl⟩ := (ab u).mp hu
      exact ⟨_,(q _).mpr ⟨_,b,(ac _).mpr ⟨a,c,ha,hc,rfl⟩,hb,rfl⟩,a,b,c,_,_,rfl,rfl,rfl,rfl⟩
    · rintro _ _ y _ _ _ ⟨a,b,c,_,_,rfl,rfl,rfl,eq⟩ ⟨a',b',c',_,_,rfl,rfl,rfl,eq'⟩
      obtain ⟨e,rfl⟩ := ordered_inj (eq.symm.trans eq')
      obtain ⟨rfl,rfl⟩ := ordered_inj e
      rfl
  exact antisymm (side A B C AB AC P Q ab ac p q) (side A C B AC AB Q P ac ab q p)

/-- Product regrouping that keeps the middle original factor as left
coordinate: ((a,b),c) ↔ (b,(a,c)). -/
theorem product_regroup_middle {A B C AB AC P Q : M.obj}
    (ab : M.Product A B AB) (ac : M.Product A C AC) (p : M.Product AB C P) (q : M.Product B AC Q) :
    M.Equinum P Q := by
  let X (x y : M.obj) := ∃ a b c u v, u = M.ordered a b ∧ v = M.ordered a c ∧
    x = M.ordered u c ∧ y = M.ordered b v
  let pars := M.env A
  obtain ⟨r,hr⟩ := M.relate P Q pars
    (fun s => ∃ a b c u v, u = M.ordered a b ∧ v = M.ordered a c ∧
      s 0 = M.ordered u c ∧ s 1 = M.ordered b v) (by sets16410)
  obtain ⟨s,hs⟩ := M.relate Q P pars
    (fun s => ∃ a b c u v, u = M.ordered a b ∧ v = M.ordered a c ∧
      s 1 = M.ordered u c ∧ s 0 = M.ordered b v) (by sets16410)
  change M.Rel P Q r X at hr
  change M.Rel Q P s (fun y x => X x y) at hs
  refine antisymm (disjoint_codes hr (fun x hx => ?_) ?_) (disjoint_codes hs (fun y hy => ?_) ?_)
  · obtain ⟨u,c,hu,hc,rfl⟩ := (p x).mp hx
    obtain ⟨a,b,ha,hb,rfl⟩ := (ab u).mp hu
    exact ⟨_,(q _).mpr ⟨b,_,hb,(ac _).mpr ⟨a,c,ha,hc,rfl⟩,rfl⟩,a,b,c,_,_,rfl,rfl,rfl,rfl⟩
  · rintro _ _ y _ _ _ ⟨a,b,c,_,_,rfl,rfl,rfl,e⟩ ⟨a',b',c',_,_,rfl,rfl,rfl,f⟩
    obtain ⟨rfl,e⟩ := ordered_inj (e.symm.trans f)
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    rfl
  · obtain ⟨b,v,hb,hv,rfl⟩ := (q y).mp hy
    obtain ⟨a,c,ha,hc,rfl⟩ := (ac v).mp hv
    exact ⟨_,(p _).mpr ⟨_,c,(ab _).mpr ⟨a,b,ha,hb,rfl⟩,hc,rfl⟩,a,b,c,_,_,rfl,rfl,rfl,rfl⟩
  · rintro _ _ x _ _ _ ⟨a,b,c,_,_,rfl,rfl,e,rfl⟩ ⟨a',b',c',_,_,rfl,rfl,f,rfl⟩
    obtain ⟨e,rfl⟩ := ordered_inj (e.symm.trans f)
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    rfl

theorem equinum_transitive {a b c : M.obj} (h : M.Equinum a b) (k : M.Equinum b c) :
    M.Equinum a c :=
  antisymm (ZFCModel.trans (small_of_equinum h) (small_of_equinum k))
    (ZFCModel.trans (sym_bound k) (sym_bound h))

/-- If one old allocation piece B has mass |B|/oldDen, rescale its
numerator by the other old denominator. Its assigned dyadic mass is
unchanged after taking the new common denominator. -/
theorem rescale_left_piece {B other weight oldDen newDen Bweight Bother P : M.obj}
    (bw : M.Product B weight Bweight) (bo : M.Product B other Bother)
    (prod : M.Product Bother weight P) (den : M.Product oldDen other newDen)
    (eq : M.Equinum Bweight oldDen) : M.Equinum P newDen := by
  obtain ⟨Q,hQ⟩ := M.cartesian Bweight other
  exact equinum_transitive (product_exchange_middle bo bw prod hQ)
    (product_equinum hQ den eq (antisymm (M.refl_bound other) (M.refl_bound other)))

theorem rescale_right_piece {B other weight oldDen newDen Bweight Bother P : M.obj}
    (bw : M.Product B weight Bweight) (bo : M.Product B other Bother)
    (prod : M.Product Bother weight P) (den : M.Product other oldDen newDen)
    (eq : M.Equinum Bweight oldDen) : M.Equinum P newDen := by
  obtain ⟨Q,hQ⟩ := M.cartesian other Bweight
  exact equinum_transitive (product_regroup_middle bo bw prod hQ)
    (product_equinum hQ den (antisymm (M.refl_bound other) (M.refl_bound other)) eq)

end IU16410.SINMetric

#print axioms IU16410.SINMetric.product_atMost
#print axioms IU16410.SINMetric.product_equinum
#print axioms IU16410.SINMetric.product_exchange_middle
#print axioms IU16410.SINMetric.product_regroup_middle
#print axioms IU16410.SINMetric.rescale_left_piece
#print axioms IU16410.SINMetric.rescale_right_piece
