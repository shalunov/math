import IU13BNativeRule5QuotientPacked

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

theorem Labels.space_rank {δ H D A S : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (dr : V.mem D (V.app H δ)) (ar : V.mem A (V.app H δ))
    (s : ∀ f, V.mem f S ↔ V.Map f D A) : V.mem S (V.app H δ) := by
  obtain ⟨T,t⟩ := V.cartesian D A
  refine rank_subset_mem h (rank_power_mem d h (limit_rank_product_object d h dr ar t)) ?_
  intro f fs
  have fm := (s _).mp fs
  apply (V.laws.power_spec _ _).mpr
  intro z zf
  obtain ⟨x,hx,rfl⟩ := fm.1 _ zf
  exact (t _).mpr ⟨_,_,hx,(fm.2 _ hx).1,rfl⟩

/-- All internal tuples of elements of the unary range have a single
tuple-valued name over τ. First choose the seed at each coordinate,
then encode this actual tuple of seeds by one ordinal below α. -/
theorem QuotientValues.packed_tuple {δ H Ambient X Y j τ α E P Z c : V.obj}
    (qv : QuotientValues V Ambient τ α (V.app H (V.succ α)) E j P Z c)
    (d : Inaccessible V δ) (h : levels V δ H)
    (k : Inaccessible V τ) (ta : V.mem τ α) (ad : V.mem α δ) (ha : Inaccessible V α)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (load : V.sub (V.app H α) Y) (jump : V.mem α (V.app j τ))
    (fix : ∀ b, V.mem b τ → V.app j b = b)
    {n s : V.obj} (nw : V.mem n V.omega) (sm : V.Map s n Z) :
    ∃ a Q T, V.mem a α ∧ V.mem a (V.app j τ) ∧ V.Map Q τ T ∧ V.mem Q X ∧
      V.mem s Y ∧ V.atPair (V.app j Q) a s := by
  let A := V.app H (V.succ α)
  have od := d.1.1
  have td := od.1 _ ad _ ta
  have kr := h.ordinals od (at_top _ _) _ td
  have kx := inc _ kr
  have ar : V.mem A (V.app H δ) := (quotient_successor d h ad Ambient).1
  have ne : ∃ x, V.mem x A :=
    ⟨_,h.ordinals od (below_top (inaccessible_succ_mem d ad)) _ (at_top _ _)⟩
  have nk := k.1.1.1 _ k.2.1 _ nw
  have nr := h.ordinals od (at_top _ _) _ (od.1 _ td _ nk)
  have fixed (i) (hi : V.mem i n) := fix _ (k.1.1.1 _ nk i hi)
  obtain ⟨D,K,ds,km,decode⟩ := unary_level_decoder d h k td ad ha e tx ty inc load jump
  have sr : V.mem (V.app H τ) (V.app H δ) :=
    (h.2 _ (at_top _ _) _).mpr ⟨_,td,fun _ z => z⟩
  have Kx := inc _ (rank_map_mem d h (rank_subset_mem h kr ds) sr km)
  obtain ⟨z,zm,pick⟩ := Labels.choose_seeds qv sm
  obtain ⟨U,u⟩ := h.restrict od ad
  have za : V.mem z (V.app H α) := by
    rw [h.agree u od (below_top ad) (at_top _ _)]
    exact finite_seed_rank ha u nw zm
  obtain ⟨a,aa,_,key⟩ := decode _ za
  have ak := e.map_trans ty kx k.1.1.1 _ jump _ aa
  have ay := ty _ (e.1.2 _ kx).1 _ ak
  obtain ⟨S,names⟩ := V.map_space τ A
  have srank := Labels.space_rank d h kr ar names
  obtain ⟨r,rel⟩ := V.relate n S (push j (push a (V.env s)))
    (fun q => ∃ g y, V.atPair (q 2) (q 1) g ∧ V.atPair g (q 3) y ∧ V.atPair (q 4) (q 0) y)
    (by sets16410)
  change V.Rel n S r (fun i G => ∃ g y, V.atPair j G g ∧ V.atPair g a y ∧ V.atPair s i y) at rel
  obtain ⟨F,fm,read⟩ := select rel (by
    intro i hi
    obtain ⟨f,B,t,bs,bm,jf,hit⟩ := pick _ hi
    rw [← map_at e.1 jf] at hit
    have ir := (h.trans od (at_top _ _)) _ nr _ hi
    obtain ⟨G,gm,applyG⟩ :=
      Labels.resample_coordinate d h kr ar ne ds km bs bm e tx ty inc Kx ir (fixed _ hi)
    have gx := inc _ (rank_map_mem d h kr ar gm)
    have ga := applyG a z _ _ ay key (zm.2 _ hi).2 (fun _ edge => (map_at zm edge).symm) hit
    exact ⟨G,(names _).mpr gm,_,_,(e.1.2 _ gx).2,ga,(sm.2 _ hi).2⟩)
  have actual (i) (hi : V.mem i n) :
      V.mem (V.app F i) X ∧ V.Map (V.app F i) τ A ∧
      V.atPair (V.app j (V.app F i)) a (V.app s i) := by
    obtain ⟨g,y,jg,gy,sy⟩ := read _ hi
    refine ⟨(pair_domain e.1 jg).1,(names _).mp (fm.2 _ hi).1,?_⟩
    rwa [map_at e.1 jg,map_at sm sy]
  obtain ⟨T,tuples⟩ := V.map_space n A
  have tr := Labels.space_rank d h nr ar tuples
  have fx := inc _ (rank_map_mem d h nr srank fm)
  obtain ⟨Q,qm,qx,sy,qs⟩ := Labels.one_name_for_actual_target_arguments e tx ty
    (inc _ nr) (inc _ ar) kx (inc _ tr) fx (fix _ nk) fixed sm qv.range fm actual tuples
    (fun _ map => inc _ (rank_map_mem d h kr tr map)) ak
  exact ⟨a,Q,T,aa,ak,qm,qx,sy,qs⟩

end IU13B1.RankClock.Rule5
