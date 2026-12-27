import IU11121GroundScore
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
open IU11121.Extension (Controls)

theorem simultaneous (h : Local V j x a) (g : Local V j x d) :
    ∃ u, FiniteSubset V.toSets u j ∧ Controls V x a u ∧ Controls V x d u := by
  obtain ⟨_,u,fu,cu⟩ := h
  obtain ⟨_,v,fv,cv⟩ := g
  obtain ⟨t,ft,ut,vt⟩ := finite_join fu fv
  exact ⟨t,ft,mono_controls cu ut,mono_controls cv vt⟩

theorem local_diff (h : Local V j x a) (g : Local V j x d) (dif : Diff V.toSets a d t) :
    Local V j x t := by
  obtain ⟨u,fu,ca,cd⟩ := simultaneous h g
  refine ⟨fun z m => h.1 _ ((dif _).mp m).1,u,fu,?_⟩
  intro r s rx sx e
  rw [dif,dif,ca r s rx sx e,cd r s rx sx e]

theorem union_control (ca : Controls V x a u) (cd : Controls V x d u)
    (un : UnionOf V.toSets a d t) : Controls V x t u := by
  intro r s rx sx e
  rw [un,un,ca r s rx sx e,cd r s rx sx e]

theorem union_sub (h : V.sub a x) (g : V.sub d x) (un : UnionOf V.toSets a d t) : V.sub t x :=
  fun z m => ((un _).mp m).elim (h z) (g z)

theorem local_cup (h : Local V j x a) (g : Local V j x d) (un : UnionOf V.toSets a d t) :
    Local V j x t := by
  obtain ⟨u,fu,ca,cd⟩ := simultaneous h g
  exact ⟨union_sub (V := V) h.1 g.1 un,u,fu,union_control ca cd un⟩

theorem local_full (V : ZFCModel.{0}) (j x : V.obj) : Local V j x x :=
  ⟨fun _ h => h,V.empty,finite_zero V j,controls_space V x _⟩

theorem local_empty (V : ZFCModel.{0}) (j x : V.obj) : Local V j x V.empty :=
  local_diff (local_full V j x) (local_full V j x)
    (fun i => iff_of_false (V.laws.empty_spec i) (fun h => h.2 h.1))

theorem field_gen (alg : Algebra V j x b) (cl : FieldOf V j x c) :
    Generated V.toSets x b (fun e => V.mem e c) := by
  refine ⟨alg.2.1,fun _ h => local_event alg ((cl _).mp h),?_⟩
  intro y sy hy
  apply alg.2.2.2 y sy
  rintro a ⟨u,r,fin,m,h⟩
  exact hy a ((cl _).mpr ⟨raw_sub (V := V) ⟨u,r,fin,m,h⟩,u,fin,raw_controls alg.1 fin.1 h⟩)

theorem table_union {l m n : V.obj} (ta : Table V u a l) (td : Table V u d m)
    (tt : Table V u t n) (un : UnionOf V.toSets a d t) : UnionOf V.toSets l m n := by
  intro z
  rw [tt,ta,td]
  constructor
  · rintro ⟨h,r,rt,sub⟩
    exact ((un _).mp rt).elim (fun k => .inl ⟨h,r,k,sub⟩) (fun k => .inr ⟨h,r,k,sub⟩)
  · rintro (⟨h,r,ra,s⟩|⟨h,r,rd,s⟩)
    · exact ⟨h,r,(un _).mpr (.inl ra),s⟩
    · exact ⟨h,r,(un _).mpr (.inr rd),s⟩

theorem table_disjoint {l m : V.obj} (sp : Space V j x) (uj : V.sub u j)
    (ax : V.sub a x) (dx : V.sub d x) (cd : Controls V x d u)
    (ta : Table V u a l) (td : Table V u d m) (dis : Disjoint V.toSets a d) :
    Disjoint V.toSets l m := by
  intro z zl zm
  obtain ⟨w,r,ra,s⟩ := (ta _).mp zl
  exact dis r ra ((evaluates sp dx uj cd td (ax r ra) w s).mp zm)

theorem table_mono {l m : V.obj} (ta : Table V u a l) (td : Table V u d m) (sub : V.sub a d) :
    V.sub l m := by
  intro z zl
  obtain ⟨w,r,ra,s⟩ := (ta _).mp zl
  exact (td z).mpr ⟨w,r,sub _ ra,s⟩

end
end IU11121.ProductSpace

