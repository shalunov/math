import InternalDouchaCutLaws16410

/-! Construct the actual group topology and its countably indexed
ball sections from the internal rational cut diagram. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000

namespace IU16410.DouchaRoster
open ZFCModel
open SINMetric
variable {M : ZFCModel.{0}}

def RawOpen (M : ZFCModel.{0}) (A d ω zeroCode U : M.obj) : Prop :=
  M.sub U A ∧ ∀ x, M.mem x U → ∃ a b, IsRadius M ω zeroCode a b ∧
    ∀ y, M.mem y A → CutTest M d x y a b → M.mem y U

theorem dRawOpen (M : ZFCModel.{0}) (A d ω zeroCode U : Nat) :
    M.D (fun E => RawOpen M (E A) (E d) (E ω) (E zeroCode) (E U)) := by
  unfold RawOpen
  repeat first | apply dIsRadius | apply dCutTest | apply D.sub | apply D.atom |
    apply D.both | apply D.every | apply D.some | apply D.imp

def OpenAt (G : GroupCode M) (d U : M.obj) : Prop :=
  M.sub U G.carrier ∧ ∀ x, M.mem x U → ∃ q : Radius M,
    ∀ y, M.mem y G.carrier → q.small d x y → M.mem y U

theorem open_at_iff (G : GroupCode M) (d U : M.obj) :
    RawOpen M G.carrier d M.omega M.empty U ↔ OpenAt G d U := by
  constructor
  · rintro ⟨sub,local'⟩
    refine ⟨sub,fun x hx => ?_⟩
    obtain ⟨a,b,p,F⟩ := local' _ hx
    let q := actual_radius p
    exact ⟨q,fun y hy test => F _ hy ((cut_test_iff q _ _ _).mpr test)⟩
  · rintro ⟨sub,local'⟩
    refine ⟨sub,fun x hx => ?_⟩
    obtain ⟨q,h⟩ := local' _ hx
    exact ⟨q.num,q.den,radius_valid q,fun y hy p => h _ hy ((cut_test_iff q _ _ _).mp p)⟩

private theorem local_topology (G : GroupCode M) (d : M.obj) :
    ∃ t, ∀ U, M.mem U t ↔ OpenAt G d U := by
  obtain ⟨t,ht⟩ := M.cut (M.power G.carrier)
    (push G.carrier (push d (push M.omega (M.env M.empty))))
    (fun s => RawOpen M (s 1) (s 2) (s 3) (s 4) (s 0))
    (dRawOpen M 1 2 3 4 0)
  change ∀ U, M.mem U t ↔ M.mem U (M.power G.carrier) ∧ RawOpen M G.carrier d M.omega M.empty U at ht
  exact ⟨t,fun U => (ht U).trans ⟨fun h => (open_at_iff G d U).mp h.2,
    fun h => ⟨(M.laws.power_spec _ _).mpr h.1,(open_at_iff G d U).mpr h⟩⟩⟩

private theorem all_open_balls {G : GroupCode M} {d t : M.obj}
    (D : MetricCuts G d) (T : ∀ U, M.mem U t ↔ OpenAt G d U)
    {x : M.obj} (hx : M.mem x G.carrier) (q : Radius M) :
    ∃ U, M.mem U t ∧ M.mem x U ∧ ∀ y, M.mem y U ↔ M.mem y G.carrier ∧ q.small d x y := by
  obtain ⟨U,hU⟩ := M.cut G.carrier (push d (push x (push q.num (M.env q.den))))
    (fun s => CutTest M (s 1) (s 2) (s 0) (s 3) (s 4)) (dCutTest M 1 2 0 3 4)
  have ch (y) : M.mem y U ↔ M.mem y G.carrier ∧ q.small d x y :=
    (hU y).trans (and_congr_right fun _ => cut_test_iff q _ _ _)
  refine ⟨U,(T _).mpr ⟨fun y hy => ((ch y).mp hy).1,?_⟩,
    (ch _).mpr ⟨hx,D.diag x hx q⟩,ch⟩
  intro y hy
  obtain ⟨yG,xy⟩ := (ch y).mp hy
  obtain ⟨r,le,nle,xy'⟩ := D.rounded x y hx yG q xy
  obtain ⟨s,u,sum,ule⟩ := radius_positive_slack q r le nle
  exact ⟨s,fun z hz yz => (ch _).mpr ⟨hz,
    D.upper x z hx hz u q ule (D.triangle x y z hx yG hz r s u sum xy' yz)⟩⟩

private theorem small_inverse {G : GroupCode M} {d x y : M.obj} (D : MetricCuts G d)
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) (q : Radius M) (hit : q.small d x y) :
    q.small d (G.inverse x) (G.inverse y) := by
  have ix := inverse_mem G hx
  have iy := inverse_mem G hy
  have p := (D.left (G.inverse x) x y ix hx hy q).mp hit
  have xi : G.prod (G.inverse x) x = G.id := (G.inv_law x hx).1
  rw [xi] at p
  have h := (D.right (G.inverse y) G.id (G.prod (G.inverse x) y) iy G.unit_mem (product_mem G ix hy) q).mp p
  have li : G.prod G.id (G.inverse y) = G.inverse y := (G.unit_law _ iy).1
  have ry : G.prod y (G.inverse y) = G.id := (G.inv_law _ hy).2
  have rr : G.prod (G.inverse x) G.id = G.inverse x := (G.unit_law _ ix).2
  have a : G.prod (G.prod (G.inverse x) y) (G.inverse y) =
      G.prod (G.inverse x) (G.prod y (G.inverse y)) := G.assoc _ _ _ ix hy iy
  rw [li,a,ry,rr] at h
  exact D.symm _ _ iy ix q h

private theorem group_of_open_at {G : GroupCode M} {d t : M.obj}
    (D : MetricCuts G d) (T : ∀ U, M.mem U t ↔ OpenAt G d U) : GroupTopology G t := by
  refine ⟨fun _ h => ((T _).mp h).1,?_,?_,?_,?_,?_,?_⟩
  · exact (T _).mpr ⟨fun x h => (M.laws.empty_spec x h).elim,fun x h => (M.laws.empty_spec x h).elim⟩
  · exact (T _).mpr ⟨fun _ h => h,fun _ _ => ⟨twoRadius M,fun _ h _ => h⟩⟩
  · intro F hf
    refine (T _).mpr ⟨fun x hx => ?_,fun x hx => ?_⟩
    · obtain ⟨U,hU,ux⟩ := (M.laws.union_spec _ _).mp hx
      exact ((T _).mp (hf _ hU)).1 x ux
    · obtain ⟨U,hU,ux⟩ := (M.laws.union_spec _ _).mp hx
      obtain ⟨q,hq⟩ := ((T _).mp (hf _ hU)).2 x ux
      exact ⟨q,fun y hy xy => (M.laws.union_spec _ _).mpr ⟨U,hU,hq _ hy xy⟩⟩
  · intro U V W hu hv eq
    have u := (T U).mp hu
    have v := (T V).mp hv
    refine (T _).mpr ⟨fun x hx => u.1 x ((eq x).mp hx).1,fun x hx => ?_⟩
    obtain ⟨p,Fp⟩ := u.2 x ((eq x).mp hx).1
    obtain ⟨q,Fq⟩ := v.2 x ((eq x).mp hx).2
    have xG := u.1 _ ((eq x).mp hx).1
    rcases radius_le_total p q with le|le
    · exact ⟨p,fun y hy pxy => (eq _).mpr ⟨Fp _ hy pxy,Fq _ hy (D.upper _ _ xG hy p q le pxy)⟩⟩
    · exact ⟨q,fun y hy qxy => (eq _).mpr ⟨Fp _ hy (D.upper _ _ xG hy q p le qxy),Fq _ hy qxy⟩⟩
  · intro x y hx hy U hu pu
    obtain ⟨q,localU⟩ := ((T _).mp hu).2 _ pu
    obtain ⟨_,bins⟩ := dyadic_denominators (M := M)
    obtain ⟨i,hi,_,le,_⟩ := dyadic_radius_coinitial bins M.laws.infinity.1.1 q
    let p := dyadicRadius bins (M.succ i) (M.laws.infinity.1.2 _ hi)
    obtain ⟨s,hs⟩ := radius_sum_exists p p
    have sle := dyadic_sum_le_prev bins hi s hs
    obtain ⟨V,Vt,Vx,Vb⟩ := all_open_balls D T hx p
    obtain ⟨W,Wt,Wy,Wb⟩ := all_open_balls D T hy p
    refine ⟨V,W,Vt,Wt,Vx,Wy,fun a b ha hb => ?_⟩
    obtain ⟨aG,xa⟩ := (Vb _).mp ha
    obtain ⟨bG,yb⟩ := (Wb _).mp hb
    have q1 := (D.right y x a hy hx aG p).mp xa
    have q2 := (D.left a y b aG hy bG p).mp yb
    have g1 := product_mem G hx hy
    have g2 := product_mem G aG hy
    have g3 := product_mem G aG bG
    exact localU _ g3 (D.upper _ _ g1 g3 (dyadicRadius bins i hi) q le
      (D.upper _ _ g1 g3 s (dyadicRadius bins i hi) sle
        (D.triangle _ _ _ g1 g2 g3 p p s hs q1 q2)))
  · intro x hx U hu hi
    obtain ⟨q,localU⟩ := ((T _).mp hu).2 _ hi
    obtain ⟨V,Vt,Vx,Vb⟩ := all_open_balls D T hx q
    refine ⟨V,Vt,Vx,fun y hy => ?_⟩
    obtain ⟨yG,xy⟩ := (Vb _).mp hy
    exact localU _ (inverse_mem G yG) (small_inverse D hx yG q xy)


private theorem indexed_ball_sections {G : GroupCode M} {d t x : M.obj}
    (D : MetricCuts G d) (T : ∀ U, M.mem U t ↔ OpenAt G d U) (hx : M.mem x G.carrier) :
    ∃ S, ∀ q : Radius M, ∃ i U, M.mem i M.omega ∧ M.mem U t ∧
      (∀ y, M.mem y U ↔ M.mem y G.carrier ∧ q.small d x y) ∧
      ∀ y, M.mem y U ↔ M.atPair S y i := by
  obtain ⟨P,hP⟩ := M.cartesian M.omega M.omega
  obtain ⟨f,fm,fi⟩ := M.omega_square hP
  obtain ⟨S,hS⟩ := M.relate G.carrier M.omega (push f (push x (M.env d)))
    (fun s => ∃ a b r, r = M.ordered a b ∧ M.atPair (s 2) r (s 1) ∧
      CutTest M (s 4) (s 3) (s 0) a b)
    (by
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      exact (ZFCModel.D.orderedEq M 0 2 1).both ((ZFCModel.D.atPair M 8 0 4).both (dCutTest M 10 9 3 2 1)))
  change M.Rel G.carrier M.omega S (fun y i => ∃ a b r, r = M.ordered a b ∧
    M.atPair f r i ∧ CutTest M d x y a b) at hS
  refine ⟨S,fun q => ?_⟩
  let r := M.ordered q.num q.den
  have rp : M.mem r P := (hP r).mpr ⟨q.num,q.den,q.numNat,q.denNat,rfl⟩
  have fiω := (fm.2 _ rp).1
  obtain ⟨U,Ut,_,read⟩ := all_open_balls D T hx q
  refine ⟨M.app f r,U,fiω,Ut,read,fun y => ⟨?_,?_⟩⟩
  · intro hy
    obtain ⟨yG,near⟩ := (read _).mp hy
    exact (hS.2 _ _ yG fiω).mpr ⟨q.num,q.den,r,rfl,(fm.2 _ rp).2,(cut_test_iff q _ _ _).mpr near⟩
  · intro p
    have yG : M.mem y G.carrier := by
      obtain ⟨u,v,hu,_,e⟩ := hS.1 _ p
      exact (ordered_inj e).1.symm ▸ hu
    obtain ⟨a,b,w,rfl,fw,near⟩ := (hS.2 _ _ yG fiω).mp p
    have wr := fi _ _ (pair_domain fm fw).1 rp (map_at fm fw)
    obtain ⟨a',b'⟩ := ordered_inj (M := M) wr
    exact (read _).mpr ⟨yG,(cut_test_iff q _ _ _).mp (a' ▸ b' ▸ near)⟩

/-- The recognized metric diagram supplies its actual group topology,
full original metric, and internal omega-indexed ball sections. -/
theorem metric_topology_of_raw {G : GroupCode M} {d : M.obj}
    (P : RawBiPseudo M G.carrier G.mul d M.omega M.empty M.one)
    (S : CutSeparates M G.carrier d M.omega M.empty M.one) :
    ∃ t, BiMetric G t d ∧ ∀ U, M.mem U t ↔ OpenAt G d U := by
  let D := metric_cuts_of_raw P
  obtain ⟨t,T⟩ := local_topology G d
  exact ⟨t,⟨group_of_open_at D T,D.finite,D.upper,D.rounded,D.diag,
    fun _ _ hx hy ne => metric_separation_of_raw S hx hy ne,
    D.symm,D.triangle,D.left,D.right,fun _ hx => indexed_ball_sections D T hx,
    fun x _ U Ut xU => ((T U).mp Ut).2 x xU⟩,T⟩


/-- The small stage roster comprises actual metric groups, including
their canonical internally coded group topologies. -/
theorem valid_bimetric_roster (gch : M.GCH) {k : M.obj}
    (hk : M.InfiniteCard k) (small : M.mem k M.K) :
    ∃ R c, M.mem c M.K ∧ M.AtMost R c ∧
      (∀ p, M.mem p R → ∃ (G : GroupCode M) (s d : M.obj),
        p = Diagram M G.carrier G.mul G.id G.inv d ∧ BiMetric G s d) ∧
      ∀ (G : GroupCode M) (t d : M.obj), BiMetric G t d → M.AtMost G.carrier k →
        ∃ (H : GroupCode M) (f e : M.obj), M.mem (Diagram M H.carrier H.mul H.id H.inv e) R ∧
          Embedding G H f ∧ M.Onto f G.carrier H.carrier ∧
          ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∀ q : Radius M,
            (q.small d x y ↔ q.small e (M.app f x) (M.app f y)) := by
  obtain ⟨R,c,cK,cap,valid,all⟩ := valid_metric_roster gch hk small
  refine ⟨R,c,cK,cap,?_,all⟩
  intro p hp
  obtain ⟨G,d,e,P,S⟩ := valid p hp
  obtain ⟨s,metric,_⟩ := metric_topology_of_raw P S
  exact ⟨G,s,d,e,metric⟩

end IU16410.DouchaRoster

#print axioms IU16410.DouchaRoster.dRawOpen
#print axioms IU16410.DouchaRoster.metric_topology_of_raw
#print axioms IU16410.DouchaRoster.valid_bimetric_roster
