import SINMetrization16410
import Square16410

/-! A dense indexed family yields the genuine internal weight bound
    for any supplied bi-invariant metric, not only a special quotient. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxRecDepth 6000

namespace IU16411
open IU16410 ZFCModel SINMetric Classical
universe u
variable {M : ZFCModel.{0}} {G : GroupCode M} {t d A F k : M.obj}

/-- Every nonempty open set has a point from the same internally
    coded dense family. -/
def IndexedDense (G : GroupCode M) (t A F : M.obj) :=
  M.Map F A G.carrier ∧ ∀ U x, M.mem U t → M.mem x U →
    ∃ i, M.mem i A ∧ M.mem (M.app F i) U

/-- A genuine dyadic ball of an indexed center can be placed about
    any point of an arbitrary prescribed open set. -/
theorem center_ball (hd : BiMetric G t d) (dense : IndexedDense G t A F)
    {p : M.obj} (dy : DyadicDenominators M p)
    {U x : M.obj} (hu : M.mem U t) (hx : M.mem x G.carrier) (hxu : M.mem x U) :
    ∃ (i : M.obj) (_hi : M.mem i A) (n : M.obj) (hn : M.mem n M.omega),
      (dyadicRadius dy n hn).small d (M.app F i) x ∧
      ∀ y, M.mem y G.carrier → (dyadicRadius dy n hn).small d (M.app F i) y → M.mem y U := by
  obtain ⟨q,below⟩ := hd.basis x hx U hu hxu
  obtain ⟨n,hn,_,le,ne⟩ := dyadic_radius_coinitial dy M.laws.infinity.1.1 q
  let a := dyadicRadius dy n hn
  obtain ⟨b,c,sum,l⟩ := radius_positive_slack q a le ne
  let r := if a.le b then a else b
  have rA : r.le a := by
    by_cases s : a.le b
    · rw [show r = a from ite_eq_left s]
      exact (radius_le_total a a).elim id id
    · rw [show r = b from ite_eq_right s]
      exact (radius_le_total a b).resolve_left s
  have rB : r.le b := by
    by_cases s : a.le b
    · rwa [show r = a from ite_eq_left s]
    · rw [show r = b from ite_eq_right s]
      exact (radius_le_total b b).elim id id
  obtain ⟨V,v,xV,bits⟩ := hd.openBall r hx
  obtain ⟨i,hi,yV⟩ := dense.2 V x v xV
  let z := M.app F i
  have hz := (dense.1.2 i hi).1
  have rz : r.small d x z := ((bits z).mp yV).2
  have az := hd.upper x z hx hz r a rA rz
  have bz := hd.upper x z hx hz r b rB rz
  refine ⟨i,hi,n,hn,hd.symm x z hx hz a az,?_⟩
  intro y hy near
  have zy := hd.symm z y hz hy a near
  have zx := hd.symm x z hx hz b bz
  have small := hd.triangle y z x hy hz hx a b c sum zy zx
  exact below y hy (hd.upper x y hx hy c q l (hd.symm y x hy hx c small))

/-- One internal code for all balls, indexed by the images of the
    center/level pairs.  Unused indices name empty sections. -/
def BallLabel (M : ZFCModel.{0}) (inj F p d x z : M.obj) : Prop :=
  ∃ i n center den,
    M.atPair inj (M.ordered i n) z ∧ M.atPair F i center ∧ M.atPair p n den ∧
    M.atPair d (M.ordered center x) (M.ordered M.one den)

theorem weight_of_dense_centers (hd : BiMetric G t d) (hk : M.InfiniteCard k)
    (size : M.AtMost A k) (dense : IndexedDense G t A F) : WeightLE G t k := by
  obtain ⟨p,dy⟩ := dyadic_denominators (M := M)
  obtain ⟨J,j⟩ := M.cartesian A M.omega
  obtain ⟨W,w⟩ := M.cartesian k k
  have sub : M.sub M.omega k := by
    rcases hk.2 with e|lt
    · rw [e]; exact fun _ h => h
    · exact hk.1.1.1 _ lt
  obtain ⟨f,fm,fi⟩ := ZFCModel.trans (product_bound j w size (sub_bound sub)) (square hk w)
  obtain ⟨R,Rrel⟩ := M.relate G.carrier k (push f (push F (push p (push d (M.env M.one)))))
    (fun s => ∃ i n z v a b c, a = M.ordered i n ∧ b = M.ordered z (s 0) ∧
      c = M.ordered (s 6) v ∧ M.atPair (s 2) a (s 1) ∧ M.atPair (s 3) i z ∧
      M.atPair (s 4) n v ∧ M.atPair (s 5) b c)
    (by sets16410)
  have Rspec : M.Rel G.carrier k R (BallLabel M f F p d) := by
    refine ⟨Rrel.1, fun x z hx hz => (Rrel.2 _ _ hx hz).trans ?_⟩
    constructor
    · rintro ⟨i,n,u,v,a,b,c,rfl,rfl,rfl,h,g,e,y⟩
      exact ⟨i,n,u,v,h,g,e,y⟩
    · rintro ⟨i,n,u,v,h,g,e,y⟩
      exact ⟨i,n,u,v,_,_,_,rfl,rfl,rfl,h,g,e,y⟩
  refine ⟨R,?_⟩
  intro U hu x hx hxu
  obtain ⟨i,hi,n,hn,hit,below⟩ := center_ball hd dense dy hu hx hxu
  let q := dyadicRadius dy n hn
  let c := M.app F i
  let l := M.ordered i n
  have hJ : M.mem l J := (j _).mpr ⟨i,n,hi,hn,rfl⟩
  obtain ⟨ki,fp⟩ := fm.2 _ hJ
  have cG : M.mem c G.carrier := (dense.1.2 _ hi).1
  obtain ⟨V,hV,_,bits⟩ := hd.openBall q cG
  have lat (y : M.obj) (hy : M.mem y G.carrier) :
      M.atPair R y (M.app f l) ↔ q.small d c y := by
    rw [Rspec.2 _ _ hy ki]
    constructor
    · rintro ⟨i',n',c',v',p',u',w',test⟩
      have eq := fi _ _ (pair_domain fm p').1 hJ (map_at fm p')
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
      rw [← map_at dense.1 u',← map_at dy.map w'] at test
      exact test
    · intro yq
      exact ⟨i,n,c,M.app p n,fp,(dense.1.2 _ hi).2,(dy.map.2 _ hn).2,yq⟩
  refine ⟨_,V,ki,hV,(bits x).mpr ⟨hx,hit⟩,
    fun y hy => below y ((bits y).mp hy).1 ((bits y).mp hy).2,?_⟩
  intro y
  constructor
  · intro h
    obtain ⟨hy,b⟩ := (bits y).mp h
    exact (lat y hy).mpr b
  · intro h
    obtain ⟨y',i',hy,_,e⟩ := Rspec.1 _ h
    obtain ⟨rfl,_⟩ := ordered_inj (M := M) e
    exact (bits _).mpr ⟨hy,(lat _ hy).mp h⟩

/-- With exact infinite weight, a genuinely dense indexed family
    cannot have any smaller infinite internal cardinal bound. -/
theorem no_smaller_dense_centers (hd : BiMetric G t d) (w : WeightEq G t k)
    {n : M.obj} (hn : M.InfiniteCard n) (lt : M.mem n k) :
    ¬ (M.AtMost A n ∧ IndexedDense G t A F) :=
  fun ⟨sz,dn⟩ => w.2 n hn.1 lt (weight_of_dense_centers hd hn sz dn)

end IU16411
