import IU11121DisjointSum
/-! Cardinal addition, comparison and products of disjoint sums. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}

instance : _root_.Add (N V) := ⟨fun a b => (plus_exists a b).choose⟩

theorem plus_spec (a b : N V) : NatAdd V.toSets a.val b.val (a+b).val := (plus_exists a b).choose_spec

theorem plus_le {D : N V} (h : NatAdd V.toSets A.val B.val x)
    (k : NatAdd V.toSets C.val D.val y) (ac : A ≤ C) (bd : B ≤ D) :
    V.AtMost x y := by
  obtain ⟨_,_,_,_,m,eq,eq'⟩ := h
  obtain ⟨_,_,_,d,n,r,r'⟩ := k
  exact sum_bound (V := V) m n d
    (ZFCModel.trans (sym_bound eq) (ZFCModel.trans (sub_bound (N.sub.mp ac)) (small_of_equinum r)))
    (ZFCModel.trans (sym_bound eq') (ZFCModel.trans (sub_bound (N.sub.mp bd)) (small_of_equinum r')))

theorem add_iff : NatAdd V.toSets A.val B.val n ↔ n = (A+B).val := by
  constructor
  · intro h
    have e := plus_spec A B
    have eq := antisymm (plus_le h e le_rfl le_rfl) (plus_le e h le_rfl le_rfl)
    have fn := finite_num V h.1
    exact (count_eq_num fn h.1 (antisymm (V.refl_bound _) (V.refl_bound _))).symm.trans
      (count_eq_num fn (A+B).num eq)
  · rintro rfl
    exact plus_spec A B

theorem sum_count (ha : FiniteSet V a) (hb : FiniteSet V b)
    (d : Disjoint V.toSets a b) (u : UnionOf V.toSets a b t) :
    number V t = number V a + number V b :=
  N.ext ((add_iff (A := number V a) (B := number V b)).mp (split_sum ha hb d u))

theorem pieces (a b : N V) : ∃ x y, FiniteSet V x ∧ FiniteSet V y ∧
    Disjoint V.toSets x y ∧ UnionOf V.toSets x y (a+b).val ∧ number V x = a ∧ number V y = b := by
  obtain ⟨_,x,y,d,u,e,g⟩ := plus_spec a b
  have fx := finite_of_bound (V := V) (sym_bound e) a.finite
  have fy := finite_of_bound (V := V) (sym_bound g) b.finite
  exact ⟨x,y,fx,fy,d,u,((number_eq a.finite fx).mp e).symm.trans (number_val _),
    ((number_eq b.finite fy).mp g).symm.trans (number_val _)⟩

theorem plus_comm (a b : N V) : a+b = b+a := by
  obtain ⟨_,x,y,d,u,e,g⟩ := plus_spec a b
  exact N.ext ((add_iff (A := b) (B := a)).mp ⟨(a+b).num,y,x,
    fun z l r => d z r l,fun z => (u z).trans or_comm,g,e⟩)

theorem plus_zero (a : N V) : a+0 = a := by
  have d : Disjoint V.toSets a.val V.empty := fun z _ m => V.laws.empty_spec z m
  have u : UnionOf V.toSets a.val V.empty a.val :=
    fun z => (or_iff_left (V.laws.empty_spec z)).symm
  have h := sum_count a.finite (0 : N V).finite d u
  rw [number_val,number_val] at h
  exact h.symm

theorem plus_assoc (a b c : N V) : a+b+c = a+(b+c) := by
  obtain ⟨x,y,fx,fy,d,t,e,g⟩ := pieces (a+b) c
  obtain ⟨u,v,fu,fv,dis,h,ea,eb⟩ := pieces a b
  obtain ⟨f,m,inj,onto⟩ := (number_eq (a+b).finite fx).mpr ((number_val _).trans e.symm)
  have ux : V.sub u (a+b).val := fun z m => (h z).mpr (.inl m)
  have vx : V.sub v (a+b).val := fun z m => (h z).mpr (.inr m)
  obtain ⟨l,ul,lm⟩ := bij_image (V := V) m inj ux
  obtain ⟨r,vr,rm⟩ := bij_image (V := V) m inj vx
  have lx : V.sub l x := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := (lm z).mp hz
    exact (m.2 _ (ux _ hw)).1
  have rx : V.sub r x := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := (rm z).mp hz
    exact (m.2 _ (vx _ hw)).1
  have fl := fin_sub fx lx
  have fr := fin_sub fx rx
  obtain ⟨w,un⟩ := union_set V r y
  have dw : Disjoint V.toSets r y := fun z hz => d z (rx z hz)
  have dl : Disjoint V.toSets l w := by
    intro z zl zw
    rcases (un z).mp zw with zr|zy
    · obtain ⟨i,hi,rfl⟩ := (lm z).mp zl
      obtain ⟨k,hk,q⟩ := (rm _).mp zr
      exact dis i hi (inj k i (vx _ hk) (ux _ hi) q ▸ hk)
    · exact d z (lx z zl) zy
  have uw : UnionOf V.toSets l w (a+b+c).val := by
    intro z
    rw [t,un]
    constructor
    · rintro (zx|zy)
      · obtain ⟨i,hi,rfl⟩ := onto z zx
        exact ((h _).mp hi).elim (fun l => .inl ((lm _).mpr ⟨_,l,rfl⟩))
          (fun r => .inr (.inl ((rm _).mpr ⟨_,r,rfl⟩)))
      · exact .inr (.inr zy)
    · exact fun l => l.elim (fun p => .inl (lx _ p)) (fun r => r.imp_left (rx _))
  have q := sum_count fl (finite_union fr fy un) dl uw
  rwa [number_val,sum_count fr fy dw un,← (number_eq fu fl).mp ul,
    ← (number_eq fv fr).mp vr,ea,eb,g] at q

theorem left_dist (a b c : N V) : a*(b+c) = a*b + a*c := by
  obtain ⟨x,y,fx,fy,d,h,ex,ey⟩ := pieces b c
  obtain ⟨p,hp⟩ := V.cartesian a.val x
  obtain ⟨q,hq⟩ := V.cartesian a.val y
  obtain ⟨r,hr⟩ := V.cartesian a.val (b+c).val
  have dis : Disjoint V.toSets p q := by
    intro t pt qt
    obtain ⟨_,w,_,wx,e⟩ := (hp _).mp pt
    obtain ⟨_,z,_,zy,g⟩ := (hq _).mp qt
    exact d _ wx ((ordered_inj (M := V) (e.symm.trans g)).2.symm ▸ zy)
  have un : UnionOf V.toSets p q r := by
    intro z
    rw [hr,hp,hq]
    constructor
    · rintro ⟨i,w,ia,wh,rfl⟩
      exact ((h _).mp wh).elim (fun t => .inl ⟨_,_,ia,t,rfl⟩) (fun t => .inr ⟨_,_,ia,t,rfl⟩)
    · rintro (⟨i,w,ia,wh,rfl⟩|⟨i,w,ia,wh,rfl⟩)
      · exact ⟨_,_,ia,(h _).mpr (.inl wh),rfl⟩
      · exact ⟨_,_,ia,(h _).mpr (.inr wh),rfl⟩
  have t := sum_count (finite_prod a.finite fx hp) (finite_prod a.finite fy hq) dis un
  rwa [count_prod hr,prod_count a.finite fx hp,prod_count a.finite fy hq,number_val,ex,ey] at t

end
end IU11121.ProductSpace
