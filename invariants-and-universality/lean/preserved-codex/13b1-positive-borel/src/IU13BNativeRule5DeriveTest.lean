import IU13BNativeRule5DeriveBinary

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


def derivedTest (V : ZFCModel.{0}) (eq : Bool) (U τ E p q : V.obj) : Prop :=
  ∃ f, V.mem f U ∧ ∃ g, V.mem g U ∧ ∃ a, V.mem a U ∧ ∃ b, V.mem b U ∧
  ∃ B, V.mem B U ∧ ∃ T, V.mem T U ∧ ∃ z, V.mem z U ∧
  p = V.ordered f a ∧ q = V.ordered g b ∧ derivedBinaryMask V eq U τ f g B ∧
  Scope.TowerValue V U E V.two B T ∧ V.mem z T ∧ V.atPair z V.empty a ∧ V.atPair z V.one b

theorem derive_test_iff (eq : Bool)
    {δ H Ambient X Y j τ α W N L Wr I E U D G A f g a b : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (tr : V.isTrans Ambient) (incl : V.sub (V.app H δ) Ambient)
    (ad : V.mem α δ) (ha : Inaccessible V α) (wa : levels V α W)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (load : V.sub (V.app W α) Y)
    (ns : SupportStock V V.two τ (V.app N V.two))
    (ls : SupportStock V V.two α (V.app L V.two))
    (er : V.mem E (V.app H δ)) (tower : ActualDerivedTower V N L j I E U)
    (nr : V.mem N (V.app H δ)) (nm : V.Map N V.omega Wr)
    (dm : V.sub D τ) (gm : V.sub G τ) (fmap : V.Map f D A) (gmap : V.Map g G A)
    (fr : V.mem f (V.app H δ)) (gr : V.mem g (V.app H δ))
    (aa : V.mem a α) (ba : V.mem b α) :
    derivedTest V eq Ambient τ E (V.ordered f a) (V.ordered g b) ↔
      derivedRelation V eq (V.app j f) (V.app j g) a b := by
  have tr₀ := h.trans d.1.1 (at_top _ _)
  have zω := V.laws.infinity.1.1
  have w1 := V.laws.infinity.1.2 _ zω
  have w2 : V.mem V.two V.omega := V.laws.infinity.1.2 _ w1
  obtain ⟨B,bs,mask,read⟩ := derive_binary_mask eq tr (incl _ fr) (incl _ gr) dm gm fmap gmap ns
  have br := rank_subset_mem h (derived_edge_mem tr₀ nr (nm.2 _ w2).2) bs
  have ord := wa.ordinals ha.1.1 (at_top _ _)
  have pair {x y} (hx : V.mem x (V.app W α)) (hy : V.mem y (V.app W α)) :=
    rank_limit_closed_ordered wa ha.1.1 (inaccessible_no_last_rank ha) hx hy
  have p := pair (ord _ (ha.1.1.1 _ ha.2.1 _ zω)) (ord _ aa)
  have q := pair (ord _ (ha.1.1.1 _ ha.2.1 _ w1)) (ord _ ba)
  have sy : V.mem (binarySeed V a b) Y := load _ (rank_pair_mem ha wa p q)
  have compare := derive_compare_transfer e tx ty (inc _ fr) (inc _ gr) (inc _ br) read sy
  have se := tower.read _ w2 _ bs (binarySeed V a b)
  rw [and_iff_right (binary_in_stock ls aa ba),compare] at se
  have key := (tower.keys (V.ordered V.two B)).mpr ⟨_,_,_,w2,(nm.2 _ w2).2,bs,rfl⟩
  have hit := (tower.map.2 _ key).2
  have tt := incl _ (derived_edge_mem tr₀ er hit)
  constructor
  · rintro ⟨f',_,g',_,a',_,b',_,C,cu,T,_,z,_,pf,qg,m,⟨_,_,rfl,ct⟩,zt,za,zb⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) pf
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) qg
    rw [derived_binary_mask_unique tr cu (incl _ br) m mask] at ct
    rw [← map_at tower.map ct] at zt
    have sl := ((tower.read _ w2 _ bs _).mp zt).1
    rw [derived_binary_seed_unique ls sl za zb] at zt
    exact se.mp zt
  · intro cmp
    have sz := se.mpr cmp
    have two := tr₀ _ (rank_omega_mem d h) _ w2
    have au := incl _ (h.ordinals d.1.1 (at_top _ _) _ (d.1.1.1 _ ad _ aa))
    have bu := incl _ (h.ordinals d.1.1 (at_top _ _) _ (d.1.1.1 _ ad _ ba))
    exact ⟨f,incl _ fr,g,incl _ gr,a,au,b,bu,B,incl _ br,_,tt,_,tr _ tt _ sz,rfl,rfl,mask,
      ⟨_,incl _ (rank_limit_closed_ordered h d.1.1 (inaccessible_no_last_rank d) two br),rfl,hit⟩,
      sz,binary_entries V a b⟩

end IU13B1.RankClock.Rule5
