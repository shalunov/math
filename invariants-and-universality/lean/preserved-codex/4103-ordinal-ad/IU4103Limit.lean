import IU4103Contributions
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}


theorem limitSolved (H : ZF V) (oa : ord a) (ot : ord t) (ta : le t a)
    (mo : rowMono Q a) (rules' : rules R θ) (lb : lastBase t b)
    (sys : ∀ w, w ∈ J ↔ competing Q a θ R C t w)
    (old : solved Q a θ R C b h) (gj : vector j θ t)
    (e : ∀ i y, val j i y ↔ i ∈ θ ∧ combined h W b t i y)
    (hw : omega w) (gW : fam W (el w)) (gB : fam B (el w))
    (all : ∀ n f, val W n f → competing Q a θ R C t f)
    (cap : ∀ m U f, val B m U → val W m f → boundedOn f U b)
    (stop : ∀ U, exceptional Q a R U → small J t U →
      ∃ n, n ∈ w ∧ ∀ m X, sub n m → val B m X → sub U X)
    (reach : reachesAll Q a θ R C t j) :
    solved Q a θ R C t j := by
  have ob := ordMember ot lb.1
  have gh := vNarrow H oa ob old.1.1.1 old.1.2.1
  have keep : advances θ h j :=
    fun _ _ _ _ => limitKeeps ot gj (vWide ot (.inl lb.1) gh) e
  have cov := extendCover H oa ot lb old keep reach
  have g (n f : V) (v : val W n f) : vector f θ t :=
    vNarrow H oa ot (all _ _ v).1.1 (all _ _ v).2.1
  refine ⟨⟨⟨vWide oa ta gj,?_⟩,fun _ _ _ k => subOfLe ot (typed gj k).2,
    limitCaps e old.1.2.2 (fun _ _ k => (all _ _ k).2.2)⟩,cov⟩
  intro p S T Z hp hr
  obtain ⟨sθ,tθ,_⟩ := ruleData rules' hp hr
  obtain ⟨s,js,_⟩ := supExists H ot gj S
  obtain ⟨v,jt,_⟩ := supExists H ot gj T
  have ov := ordSup ot gj jt
  obtain ⟨d,ds⟩ := tailExists H s ov
  refine ⟨s,v,d,js,jt,ds,?_⟩
  by_cases high : b ∈ v
  case neg =>
    obtain ⟨x,sx,_⟩ := supExists H oa old.1.1.1 S
    exact inheritedRule H oa mo old.1.1 hp hr (limitLow ot lb.1 gh gj e jt high)
      sx (keep S sθ x s sx js) ds
  have allowed (n f y l : V) (nf : val W n f) (ft : sup f T y) (by' : b ∈ y)
      (tl : tail s y l) : allows Q l Z :=
    atHighRule H oa ob mo hp hr sθ old keep (all _ _ nf).1 (all _ _ nf).2.2
      (fun _ k z => highRetained H ot lb.1 gj g e js nf k z) js ft by' tl
  by_cases mx : ∃ r, le r a ∧ allows Q r Z ∧ ∀ z, le z a → allows Q z Z → le z r
  · obtain ⟨r,ra,rl,top⟩ := mx
    refine allowDown H mo (closedBound H ov (ordLe oa ra) ds ?_) ra rl
    intro x xv
    obtain ⟨n,f,y,nf,ft,by',xy⟩ := highAt H ot lb.1 gh g e jt high xv
    have oy := ordSup oa (all _ _ nf).1.1 ft
    obtain ⟨l,tl⟩ := tailExists H s oy
    have ya := leSub H oy oa (subSup oa (all _ _ nf).1.1 ft)
    exact ⟨y,l,oy,xy,tl,top _ (leTrans oa (lengthLe H oy tl) ya) (allowed n f y l nf ft by' tl)⟩
  by_cases sm : small J t T
  · have st := stop T ⟨p,S,Z,hp,hr,mx⟩ sm
    obtain ⟨n,f,nf,ft,_⟩ := smallTargetAttained H ot lb.1 hw gW g gB cap st gh gj e jt high
    exact allowed n f v d nf ft high ds
  · have r := notSmall H oa ot sys sm
    have vt := supEq H jt (reach T tθ r)
    subst v
    exact atTopRule H oa ot ta mo hp hr sθ cov r js ds

theorem blockReach (H : ZF V) (oa : ord a) (ot : ord t) (ta : le t a)
    (mo : rowMono Q a) (lb : lastBase t b)
    (sys : ∀ w, w ∈ J ↔ competing Q a θ R C t w)
    (gj : vector j θ t) (e : ∀ i y, val j i y ↔ i ∈ θ ∧ combined h W b t i y)
    (rows : ∀ n f, val W n f → vector f θ t)
    (cof : ∀ x, x ∈ t → ∃ n f y D X, val W n f ∧ x ∈ y ∧ b ∈ y ∧ y ∈ t ∧
      adds C D X b ∧ small J t X ∧ solved Q a θ R D y f) :
    reachesAll Q a θ R C t j := by
  intro U su r
  obtain ⟨v,p,_⟩ := supExists H ot gj U
  suffices v = t from this ▸ p
  refine reachesLimit H ot lb.1 gj e rows ?_ p
  intro x xt
  obtain ⟨n,f,y,D,X,nf,xy,by',yt,add,sm,sol⟩ := cof x xt
  obtain ⟨k,u,g,c,s,l⟩ := compression H oa ot ta mo lb sys sm add r
  have oy := ordMember ot yt
  have rr : canReach Q a θ R D y U := ⟨k,u,g,c,s,subTrans (ot.1 _ yt) l⟩
  exact ⟨n,f,y,nf,reachesTop H oa oy sol su rr,by',xy⟩
end IU4103
