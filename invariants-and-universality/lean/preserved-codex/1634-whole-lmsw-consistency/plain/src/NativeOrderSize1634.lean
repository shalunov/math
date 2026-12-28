import NativePlainSecond1634

/-! The grid, the two tiers and the coherent product are bounded by
the third cardinal in the same ground. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}

variable {P Q : Poset V}

theorem upper_bound (c : Coded V P) (l : V.AtMost T k)
    (h : ∀ p, P.valid p → V.mem p T) : OrderSize P k := by
  obtain ⟨S,_,u,_⟩ := c
  exact ⟨S,u,IU16410.ZFCModel.trans (sub_bound fun _ t => h _ ((u _).mp t)) l⟩

theorem row_size (v : Scale V) (i : V.InfiniteCard k) (n : V.Next k K)
    (l : V.AtMost k V.omegaTwo) : OrderSize (rows V v.c V.omegaTwo K) v.c := by
  have j := higher (inf_two V) v.third.1
  obtain ⟨S,s,g⟩ := small_universe (inf_two V) j v.third.2 (V.refl_bound _)
  obtain ⟨Z,z⟩ := V.cartesian v.c V.omegaTwo
  have a := product_low z j (V.refl_bound _) (sub_bound (j.1.1.1 _ v.third.1.2.1))
  obtain ⟨T,t,h⟩ := small_universe (inf_two V) j v.third.2 a
  obtain ⟨W,w⟩ := V.cartesian S T
  apply upper_bound (row_coded _ _ _ _) (product_low w j g h)
  rintro _ ⟨d,r,rfl,m⟩
  have b := (data_iff i n).mp m
  exact (w _).mpr ⟨d,r,(s _).mpr ⟨b.sub,IU16410.ZFCModel.trans b.dom l⟩,
    (t _).mpr ⟨fun _ u => (z _).mpr (by
      obtain ⟨x,y,p,q,e⟩ := b.edge _ u
      exact ⟨x,y,b.sub _ p,q,e⟩),IU16410.ZFCModel.trans b.size l⟩,rfl⟩

theorem pair_size (i : V.InfiniteCard k) (s : OrderSize P k) (t : OrderSize Q k) :
    OrderSize (pairOrder V P Q) k := by
  obtain ⟨X,x,u⟩ := s
  obtain ⟨Y,y,v⟩ := t
  obtain ⟨W,w⟩ := V.cartesian X Y
  refine ⟨W,fun p => ?_,product_low w i u v⟩
  rw [w]
  simp only [x,y]
  rfl

theorem block_size (v : Scale V) : OrderSize (block v) v.c := by
  have b := inf_two V
  have s := row_size v (inf_one V) V.laws.omegaTwo_spec
    (sub_bound (b.1.1.1 _ V.laws.omegaTwo_spec.2.1))
  have t := row_size v ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec (sub_bound (inf_sub b))
  obtain ⟨W,w,k⟩ := pair_size (higher b v.third.1) s t
  exact upper_bound (lock_coded _ _ _ _) k fun _ h => (w _).mpr h.1

theorem plain_size (D : Orders v) : OrderSize D.plain v.c := by
  have b := higher (inf_two V) v.third.1
  have g := grid_size b (product_low D.small b
    (sub_bound (b.1.1.1 _ v.third.1.2.1)) (sub_bound (inf_sub b)))
  exact pair_size b g (block_size v)

end Lock
end
end IU1634.Native
