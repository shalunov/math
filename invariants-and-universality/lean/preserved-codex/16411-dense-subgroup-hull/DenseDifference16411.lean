import MetricDensityBasis16411
import UnionBound16410
import Iteration16410

/-! A concrete internal set constructor for one stage of generation
by differences. All points, maps and indexing sets belong to M. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option maxRecDepth 7600

namespace IU16411.DenseHull
open IU16410 ZFCModel Classical
variable {M : ZFCModel.{0}} (G : GroupCode M)

def diff (x y : M.obj) : M.obj := G.prod x (G.inverse y)

theorem product_mem {a b : M.obj} (ha : M.mem a G.carrier) (hb : M.mem b G.carrier) :
    M.mem (G.prod a b) G.carrier := by
  obtain ⟨D,pr,hm⟩ := G.binary
  exact (hm.2 _ ((pr _).mpr ⟨a,b,ha,hb,rfl⟩)).1

theorem inverse_mem {a : M.obj} (ha : M.mem a G.carrier) :
    M.mem (G.inverse a) G.carrier :=
  (G.unary.2 _ ha).1

theorem diff_mem {a b : M.obj} (ha : M.mem a G.carrier) (hb : M.mem b G.carrier) :
    M.mem (diff G a b) G.carrier :=
  product_mem G ha (inverse_mem G hb)

def DiffEdge (M : ZFCModel.{0}) (mu inv x y z : M.obj) : Prop :=
  ∃ v a, M.atPair inv y v ∧ a = M.ordered x v ∧ M.atPair mu a z

def DiffSet (G : GroupCode M) (X Y : M.obj) : Prop :=
  ∀ z, M.mem z Y ↔ ∃ x y, M.mem x X ∧ M.mem y X ∧ z = diff G x y

theorem diff_edge {x y z : M.obj} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    DiffEdge M G.mul G.inv x y z ↔ z = diff G x y := by
  obtain ⟨D,hD,hm⟩ := G.binary
  constructor
  · rintro ⟨v,a,hv,rfl,ha⟩
    have e := map_at G.unary hv
    subst v
    exact (map_at hm ha).symm
  · rintro rfl
    exact ⟨_,_,(G.unary.2 _ hy).2,rfl,
      (hm.2 _ ((hD _).mpr ⟨x,G.inverse y,hx,inverse_mem G hy,rfl⟩)).2⟩

private def RawDiffSet (M : ZFCModel.{0}) (mu inv X Y : M.obj) : Prop :=
  ∀ z, M.mem z Y ↔ ∃ x y, M.mem x X ∧ M.mem y X ∧ DiffEdge M mu inv x y z

private theorem raw_eq {X Y : M.obj} (sub : M.sub X G.carrier) :
    RawDiffSet M G.mul G.inv X Y ↔ DiffSet G X Y := by
  unfold RawDiffSet DiffSet
  exact forall_congr' fun _ => iff_congr Iff.rfl
    (exists_congr fun x => exists_congr fun y => and_congr_right fun hx =>
      and_congr_right fun hy => diff_edge G (sub _ hx) (sub _ hy))

private theorem raw_exists {X : M.obj} (sub : M.sub X G.carrier) :
    ∃ Y, M.sub Y G.carrier ∧ RawDiffSet M G.mul G.inv X Y := by
  obtain ⟨Y,hY⟩ := M.cut G.carrier (push X (push G.mul (M.env G.inv)))
    (fun s => ∃ x y, M.mem x (s 1) ∧ M.mem y (s 1) ∧ DiffEdge M (s 2) (s 3) x y (s 0))
    (by unfold DiffEdge; sets16410)
  refine ⟨Y,fun z hz => ((hY z).mp hz).1,fun z => ?_⟩
  constructor
  · exact fun hz => ((hY z).mp hz).2
  · rintro ⟨x,y,hx,hy,e⟩
    have eq := (diff_edge G (sub _ hx) (sub _ hy)).mp e
    exact (hY z).mpr ⟨eq.symm ▸ diff_mem G (sub _ hx) (sub _ hy),x,y,hx,hy,e⟩

/-- One genuine internal map simultaneously computes the difference set
of every subset of the carrier, not an external function on model sets. -/
theorem difference_map :
    ∃ f, M.Map f (M.power G.carrier) (M.power G.carrier) ∧
      ∀ X, M.sub X G.carrier → DiffSet G X (M.app f X) := by
  obtain ⟨r,hr⟩ := M.relate (M.power G.carrier) (M.power G.carrier) (push G.mul (M.env G.inv))
    (fun s => RawDiffSet M (s 2) (s 3) (s 0) (s 1))
    (by unfold RawDiffSet DiffEdge; sets16410)
  change M.Rel (M.power G.carrier) (M.power G.carrier) r (RawDiffSet M G.mul G.inv) at hr
  obtain ⟨f,h,spec⟩ := select hr fun X hx => by
    obtain ⟨Y,hy,raw⟩ := raw_exists G ((M.laws.power_spec _ _).mp hx)
    exact ⟨Y,(M.laws.power_spec _ _).mpr hy,raw⟩
  exact ⟨f,h,fun X hx => (raw_eq G hx).mp (spec X ((M.laws.power_spec _ _).mpr hx))⟩

theorem difference_small {X Y k : M.obj} (hx : M.sub X G.carrier) (d : DiffSet G X Y)
    (hk : M.InfiniteCard k) (small : M.AtMost X k) : M.AtMost Y k := by
  obtain ⟨Q,hQ⟩ := M.cartesian X X
  obtain ⟨K,hK⟩ := M.cartesian k k
  obtain ⟨r,hr⟩ := M.relate Y Q (push G.mul (M.env G.inv))
    (fun s => ∃ x y, s 1 = M.ordered x y ∧ DiffEdge M (s 2) (s 3) x y (s 0))
    (by unfold DiffEdge; sets16410)
  change M.Rel Y Q r (fun z w => ∃ x y, w = M.ordered x y ∧ DiffEdge M G.mul G.inv x y z) at hr
  refine ZFCModel.trans (disjoint_codes hr ?_ ?_)
    (ZFCModel.trans (product_bound hQ hK small small) (square hk hK))
  · intro z hz
    obtain ⟨x,y,hx',hy',rfl⟩ := (d _).mp hz
    exact ⟨_,(hQ _).mpr ⟨x,y,hx',hy',rfl⟩,x,y,rfl,
      (diff_edge G (hx _ hx') (hx _ hy')).mpr rfl⟩
  · rintro z z' w _ _ hw ⟨x,y,e,h⟩ ⟨x',y',e',h'⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (e.symm.trans e')
    obtain ⟨a,b,ha,hb,ab⟩ := (hQ _).mp hw
    have wEq : M.ordered x y = M.ordered a b := e.symm.trans ab
    obtain ⟨rfl,rfl⟩ := ordered_inj wEq
    exact ((diff_edge G (hx _ ha) (hx _ hb)).mp h).trans
      (((diff_edge G (hx _ ha) (hx _ hb)).mp h').symm)

theorem difference_contains {X Y : M.obj} (hx : M.sub X G.carrier) (idX : M.mem G.id X)
    (d : DiffSet G X Y) : M.sub X Y := by
  have ei : G.inverse G.id = G.id :=
    ((G.unit_law _ (inverse_mem G G.unit_mem)).2).symm.trans (G.inv_law _ G.unit_mem).1
  intro x hx'
  apply (d x).mpr
  exact ⟨x,G.id,hx',idX,by simpa only [diff,ei,GroupCode.prod] using ((G.unit_law x (hx _ hx')).2).symm⟩

/-- The initial range+unit set is coded and stays within the same bound. -/
theorem seed {t A F k : M.obj} (c : IndexedDense G t A F) (ha : M.AtMost A k)
    (hk : M.InfiniteCard k) :
    ∃ X, M.sub X G.carrier ∧ M.mem G.id X ∧ M.AtMost X k ∧
      ∀ U x, M.mem U t → M.mem x U → ∃ y, M.mem y X ∧ M.mem y U := by
  obtain ⟨g,hg,inj⟩ := ha
  obtain ⟨X,hX⟩ := M.cut G.carrier (push G.id (push A (M.env F)))
    (fun s => s 0 = s 1 ∨ ∃ i, M.mem i (s 2) ∧ M.atPair (s 3) i (s 0)) (by sets16410)
  have sub : M.sub X G.carrier := fun z hz => ((hX z).mp hz).1
  have unit : M.mem G.id X := (hX _).mpr ⟨G.unit_mem,.inl rfl⟩
  refine ⟨X,sub,unit,?_,?_⟩
  · obtain ⟨R,hR⟩ := M.relate X (M.succ k) (push G.id (push k (push F (M.env g))))
      (fun s => (s 0 = s 2 ∧ s 1 = s 3) ∨
        ∃ i, M.atPair (s 4) i (s 0) ∧ M.atPair (s 5) i (s 1)) (by sets16410)
    change M.Rel X (M.succ k) R (fun z v => (z = G.id ∧ v = k) ∨
      ∃ i, M.atPair F i z ∧ M.atPair g i v) at hR
    have ωle : M.sub M.omega k := hk.2.elim (fun e => e.symm ▸ (fun _ h => h)) (hk.1.1.1 _)
    refine ZFCModel.trans (disjoint_codes hR ?_ ?_) (add_one ωle)
    · intro z hz
      rcases ((hX _).mp hz).2 with e|⟨i,hi,p⟩
      · exact ⟨k,(M.mem_succ k k).mpr (.inr rfl),.inl ⟨e,rfl⟩⟩
      · obtain ⟨v,q⟩ := hg.2 _ hi
        exact ⟨_,(M.mem_succ k _).mpr (.inl v),.inr ⟨i,p,q⟩⟩
    · rintro x y v _ _ _ (⟨e,ev⟩|⟨i,p,q⟩) (⟨f,h⟩|⟨j,p',q'⟩)
      · exact e.trans f.symm
      · exact (not_self M k (ev ▸ (pair_domain hg q').2)).elim
      · exact (not_self M k (h ▸ (pair_domain hg q).2)).elim
      · have r := inj _ _ (pair_domain hg q).1 (pair_domain hg q').1
          ((map_at hg q).trans (map_at hg q').symm)
        subst j
        exact (map_at c.1 p).symm.trans (map_at c.1 p')
  · intro U x ht hx
    obtain ⟨i,hi,h⟩ := c.2 U x ht hx
    exact ⟨_,(hX _).mpr ⟨(c.1.2 _ hi).1,.inr ⟨i,hi,(c.1.2 _ hi).2⟩⟩,h⟩

end IU16411.DenseHull
