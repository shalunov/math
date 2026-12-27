import IU4102ObserverProductMaps
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A U X E R a C g f t B Y Z F₀ θ I o : V}

structure ProjectedChart (w X u p q A B : V) : Prop where
  chart : RawChart w X A B
  fst : ∀ r x y, val u r x → (val A r y ↔ val p x y)
  snd : ∀ r x y, val u r x → (val B r y ↔ val q x y)

theorem projectChart (H : ZF V) (ch : RawChart w X p q)
    (gu : graph u (RealStream w) (RealStream w)) :
    ∃ A B, ProjectedChart w X u p q A B := by
  obtain ⟨A,gA,eA⟩ := chain H gu ch.1
  obtain ⟨B,gB,eB⟩ := chain H gu ch.2
  exact ⟨A,B,⟨gA,gB⟩,fun r x y rx => (eA r y).trans
      ⟨fun ⟨v,rv,vy⟩ => (unique gu rv rx) ▸ vy,fun xy => ⟨x,rx,xy⟩⟩,
    fun r x y rx => (eB r y).trans
      ⟨fun ⟨v,rv,vy⟩ => (unique gu rv rx) ▸ vy,fun xy => ⟨x,rx,xy⟩⟩⟩

def AlignedPair (R a p q x y : V) :=
  RawMatch R a p p x y ∧ RawMatch R a q q x y

theorem ProjectedChart.readMatch (first : ProjectedChart w X u p q A B)
    (second : ProjectedChart w X v p q C D)
    (rx : val u r x) (sy : val v s y) (same : AlignedPair R a p q x y) :
    RawMatch R a A C r s ∧ RawMatch R a B D r s :=
  ⟨fun i j ri sj => same.1 i j ((first.fst r x i rx).mp ri) ((second.fst s y j sy).mp sj),
    fun i j ri sj => same.2 i j ((first.snd r x i rx).mp ri) ((second.snd s y j sy).mp sj)⟩

def JointReindexing (w R a p q : V) : Prop :=
  ∀ x y k, maps x w w → maps y w w → k ∈ w →
    ∃ g h, OpenParam w g ∧ OpenParam w h ∧ InsideWord g x k ∧ InsideWord h y k ∧
      ∀ r i j, val g r i → val h r j →
        AlignedPair R a p q i j ∧ AlignedPair R a p q j i

theorem StreamProduct.windows (H : ZF V) (hw : omega w)
    (prod : StreamProduct w u v) (reindex : JointReindexing w R a p q)
    (first : ProjectedChart w X u p q A B) (second : ProjectedChart w X v p q C D)
    (gx : maps x w w) (kw : k ∈ w) :
    ∃ g h f t, OpenParam w g ∧ OpenParam w h ∧ OpenParam w f ∧ OpenParam w t ∧
      InsideWord f x k ∧ InsideWord t x k ∧ ChartExchange R a A B C D f t ∧
      ∀ r i j m n y, val u r i → val v r j → val g i m → val h j n → val u y m → val v y n →
        val f r y := by
  obtain ⟨l,xl⟩ := total prod.fst gx
  obtain ⟨b,xb⟩ := total prod.snd gx
  obtain ⟨g,h,og,oh,left,right,same⟩ := reindex l b k (typed prod.fst xl).2 (typed prod.snd xb).2 kw
  obtain ⟨f,of',applyF⟩ := prod.openCoupling H hw prod og oh
  obtain ⟨t,ot,applyT⟩ := prod.swap.openCoupling H hw prod og oh
  have applyG {r y i j m n : V} (ri : val u r i) (rj : val v r j)
      (im : val g i m) (jn : val h j n) (ry : val f r y) : val u y m ∧ val v y n := by
    obtain ⟨z,zm,zn⟩ := prod.pair m n (typed og.fn im).2 (typed oh.fn jn).2
    have eq := unique of'.fn (applyF r i j m n z ri rj im jn zm zn) ry
    exact eq ▸ (show val u z m ∧ val v z n from ⟨zm,zn⟩)
  have applyH {r y i j m n : V} (ri : val u r i) (rj : val v r j)
      (jm : val g j m) (inn : val h i n) (ry : val t r y) : val u y m ∧ val v y n := by
    obtain ⟨z,zm,zn⟩ := prod.pair m n (typed og.fn jm).2 (typed oh.fn inn).2
    have eq := unique ot.fn (applyT r j i m n z rj ri jm inn zm zn) ry
    exact eq ▸ (show val u z m ∧ val v z n from ⟨zm,zn⟩)
  refine ⟨g,h,f,t,og,oh,of',ot,?_,?_,?_,applyF⟩
  · intro r y ry
    obtain ⟨i,ri⟩ := total prod.fst (typed of'.fn ry).1
    obtain ⟨j,rj⟩ := total prod.snd (typed of'.fn ry).1
    obtain ⟨m,im⟩ := total og.fn (typed prod.fst ri).2
    obtain ⟨n,jn⟩ := total oh.fn (typed prod.snd rj).2
    obtain ⟨ym,yn⟩ := applyG ri rj im jn ry
    exact (prod.prefixEq x y l b m n k xl xb ym yn kw).mpr ⟨left i m im,right j n jn⟩
  · intro r y ry
    obtain ⟨i,ri⟩ := total prod.fst (typed ot.fn ry).1
    obtain ⟨j,rj⟩ := total prod.snd (typed ot.fn ry).1
    obtain ⟨m,jm⟩ := total og.fn (typed prod.snd rj).2
    obtain ⟨n,inn⟩ := total oh.fn (typed prod.fst ri).2
    obtain ⟨ym,yn⟩ := applyH ri rj jm inn ry
    exact (prod.prefixEq x y l b m n k xl xb ym yn kw).mpr ⟨left j m jm,right i n inn⟩
  · intro r y z ry rz
    obtain ⟨i,ri⟩ := total prod.fst (typed of'.fn ry).1
    obtain ⟨j,rj⟩ := total prod.snd (typed of'.fn ry).1
    obtain ⟨m,im⟩ := total og.fn (typed prod.fst ri).2
    obtain ⟨n,jn⟩ := total oh.fn (typed prod.snd rj).2
    obtain ⟨m',jm⟩ := total og.fn (typed prod.snd rj).2
    obtain ⟨n',inn⟩ := total oh.fn (typed prod.fst ri).2
    obtain ⟨ym,yn⟩ := applyG ri rj im jn ry
    obtain ⟨zm,zn⟩ := applyH ri rj jm inn rz
    obtain ⟨a₁,a₂⟩ := first.readMatch second ym zn (same i m n' im inn).1
    exact ⟨a₁,a₂,second.readMatch first yn zm (same j m' n jm jn).2⟩


end IU4102.Native
