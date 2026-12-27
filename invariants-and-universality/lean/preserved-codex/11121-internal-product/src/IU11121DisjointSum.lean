import IU11121Times
/-! Transport a disjoint partition along the internal counting bijection. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}

theorem union_set (V : ZFCModel.{0}) (a b : V.obj) : ∃ t, UnionOf V.toSets a b t := by
  refine ⟨V.sUnion (V.pair a b),fun z => ?_⟩
  rw [V.laws.union_spec]
  constructor
  · rintro ⟨w,h,m⟩
    rcases (V.laws.pair_spec _ _ _).mp h with rfl|rfl
    · exact .inl m
    · exact .inr m
  · rintro (h|h)
    · exact ⟨a,(V.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩
    · exact ⟨b,(V.laws.pair_spec _ _ _).mpr (.inr rfl),h⟩

theorem finite_union (ha : FiniteSet V a) (hb : FiniteSet V b) (t : UnionOf V.toSets a b u) :
    FiniteSet V u := fin_cover ha hb u (fun z => (t z).mp)

theorem sum_bound {a' b' t' : V.obj}
    (h : UnionOf V.toSets a b t) (k : UnionOf V.toSets a' b' t')
    (d : Disjoint V.toSets a' b') (ha : V.AtMost a a') (hb : V.AtMost b b') : V.AtMost t t' := by
  obtain ⟨f,m,i⟩ := ha
  obtain ⟨g,n,j⟩ := hb
  obtain ⟨R,r⟩ := V.relate t t' (push f (V.env g))
    (fun s => V.atPair (s 2) (s 0) (s 1) ∨ V.atPair (s 3) (s 0) (s 1)) (by sets16410)
  change V.Rel t t' R (fun x y => V.atPair f x y ∨ V.atPair g x y) at r
  apply disjoint_codes r
  · intro x hx
    rcases (h _).mp hx with l|l
    · exact ⟨_,(k _).mpr (.inl (m.2 _ l).1),.inl (m.2 _ l).2⟩
    · exact ⟨_,(k _).mpr (.inr (n.2 _ l).1),.inr (n.2 _ l).2⟩
  · rintro x y z _ _ _ (p|p) (q|q)
    · exact i x y (pair_domain m p).1 (pair_domain m q).1 ((map_at m p).trans (map_at m q).symm)
    · exact (d _ (pair_domain m p).2 (pair_domain n q).2).elim
    · exact (d _ (pair_domain m q).2 (pair_domain n p).2).elim
    · exact j x y (pair_domain n p).1 (pair_domain n q).1 ((map_at n p).trans (map_at n q).symm)

theorem bij_image (m : V.Map f x y) (inj : V.InjOn f x) (sub : V.sub a x) :
    ∃ s, V.Equinum a s ∧ ∀ z, V.mem z s ↔ ∃ i, V.mem i a ∧ V.app f i = z := by
  obtain ⟨s,h⟩ := V.cut y (push a (V.env f)) (fun z =>
    ∃ i, V.mem i (z 1) ∧ V.atPair (z 2) i (z 0)) (by sets16410)
  have read (z) : V.mem z s ↔ ∃ i, V.mem i a ∧ V.app f i = z := by
    constructor
    · intro hz
      obtain ⟨_,i,hi,p⟩ := (h _).mp hz
      exact ⟨i,hi,map_at m p⟩
    · rintro ⟨i,hi,rfl⟩
      exact (h _).mpr ⟨(m.2 _ (sub _ hi)).1,i,hi,(m.2 _ (sub _ hi)).2⟩
  obtain ⟨g,mg,e⟩ := restrict_map (V := V) m sub
  refine ⟨s,⟨g,⟨mg.1,fun i hi => ⟨(read _).mpr ⟨i,hi,(e i hi).symm⟩,(mg.2 i hi).2⟩⟩,
    fun i l hi hl eq => inj i l (sub _ hi) (sub _ hl) ((e _ hi).symm.trans (eq.trans (e _ hl))),?_⟩,read⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (read _).mp hz
  exact ⟨i,hi,e i hi⟩

theorem split_sum (ha : FiniteSet V a) (hb : FiniteSet V b)
    (diff : Disjoint V.toSets a b) (h : UnionOf V.toSets a b t) :
    NatAdd V.toSets (number V a).val (number V b).val (number V t).val := by
  have fin := finite_union ha hb h
  have at' : V.sub a t := fun _ m => (h _).mpr (.inl m)
  have bt : V.sub b t := fun _ m => (h _).mpr (.inr m)
  obtain ⟨n,f,m,inj,o⟩ := size_spec fin
  obtain ⟨u,au,hu⟩ := bij_image (V := V) m inj at'
  obtain ⟨v,bv,hv⟩ := bij_image (V := V) m inj bt
  have conv {z w : V.obj} (hz : FiniteSet V z) (e : V.Equinum z w) :
      V.Equinum (number V z).val w := by
    have hw := finite_of_bound (V := V) (sym_bound e) hz
    exact (number_eq (number V z).finite hw).mpr ((number_val _).trans ((number_eq hz hw).mp e))
  refine ⟨n,u,v,?_,?_,conv ha au,conv hb bv⟩
  · intro z l r
    obtain ⟨i,hi,rfl⟩ := (hu _).mp l
    obtain ⟨j,hj,e⟩ := (hv _).mp r
    exact diff i hi (inj j i (bt _ hj) (at' _ hi) e ▸ hj)
  · intro z
    rw [hu,hv]
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := o z hz
      exact ((h _).mp hi).elim (fun l => .inl ⟨_,l,rfl⟩) (fun l => .inr ⟨_,l,rfl⟩)
    · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
      · exact (m.2 i (at' _ hi)).1
      · exact (m.2 i (bt _ hi)).1

theorem singleton_count (V : ZFCModel.{0}) (i : V.obj) : number V (V.singleton i) = 1 := by
  obtain ⟨m,e⟩ := Forcing.singleton_map V.laws i ((Forcing.one_iff V.laws V.empty).mpr rfl)
  have eq : V.Equinum (V.singleton i) V.one :=
    ⟨_,m,fun x y hx hy _ => ((Forcing.singleton_iff V.laws _ _).mp hx).trans
      ((Forcing.singleton_iff V.laws _ _).mp hy).symm,
      fun z hz => ⟨i,(Forcing.singleton_iff V.laws _ _).mpr rfl,
        e.trans ((Forcing.one_iff V.laws _).mp hz).symm⟩⟩
  exact (number_eq (finite_of_bound (V := V) (small_of_equinum eq) (1 : N V).finite)
    (1 : N V).finite).mp eq |>.trans (number_val 1)

theorem fin_single (V : ZFCModel.{0}) (i : V.obj) : FiniteSet V (V.singleton i) :=
  (Forcing.finite_singleton V.laws ((Forcing.singleton_iff V.laws i i).mpr rfl)).2

theorem plus_exists (a b : N V) : ∃ c : N V, NatAdd V.toSets a.val b.val c.val := by
  obtain ⟨p,hp⟩ := V.cartesian (V.singleton V.empty) a.val
  obtain ⟨q,hq⟩ := V.cartesian (V.singleton V.one) b.val
  have l := prod_count (fin_single V _) a.finite hp
  have r := prod_count (fin_single V _) b.finite hq
  rw [singleton_count,number_val,times_one] at l r
  obtain ⟨u,hu⟩ := union_set V p q
  refine ⟨number V u,?_⟩
  have d : Disjoint V.toSets p q := by
    intro z m n
    obtain ⟨x,y,hx,_,e⟩ := (hp _).mp m
    obtain ⟨w,v,hw,_,g⟩ := (hq _).mp n
    exact Forcing.one_ne V.laws (((Forcing.singleton_iff V.laws _ _).mp hw).symm.trans
      (((ordered_inj (M := V) (e.symm.trans g)).1.symm).trans ((Forcing.singleton_iff V.laws _ _).mp hx)))
  have t := split_sum (finite_prod (fin_single V _) a.finite hp)
    (finite_prod (fin_single V _) b.finite hq) d hu
  rwa [l,r] at t

end
end IU11121.ProductSpace
