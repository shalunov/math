import IU4102FreeCodes
import IU4102FreeWingLift
import IU4102PrefixCoupling
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o e N X p u v k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁
  r f t P s D T A B Y d : V}
variable {priv₀ local₀ local₂ : Prop}

/-- Changing the common prefix preserves both free arrays, including
the case where the second successor rank is absent. -/
theorem OpenTypedChart.reprefixFree (H : ZF V) (ha : ord a)
    (chart : PhysicalChart w a I z o N X p)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (sa : val V₀ s A) (sb : val V₁ s B)
    (one : FreeWing i j c₃ r f t D A) (two : FreeCentre i c₀ p₀ q₀ T B)
    (dw : d ∈ w) (yx : Y ∈ X) (near : Near w I z o N d A Y) :
    ∃ s' A' B', maps s' w w ∧ SameWord s s' d ∧ val V₀ s' A' ∧ val V₁ s' B' ∧
      RawBelow Y A' k ∧ FreeWing i j c₃ r f t D A' ∧ FreeCentre i c₀ p₀ q₀ T B' := by
  obtain ⟨s',A',B',gs,word,sa',sb',low,_,post,post'⟩ :=
    full.reprefix H ha chart (ha.1 _ ia _ (succMem ki)) ki ij sa sb dw yx near
  have ik := asymm H (succMem ki)
  have ai : SameSplit i A A' := post i ia ik
  have bi : SameSplit i B B' := post' i ia ik
  have aj : SameSplit j A A' := by
    by_cases ja : j ∈ a
    · exact post j ja (asymm H ((ij k).mpr (.inl (succMem ki))))
    have ra := (chart.space _).mp (typed full.graphs.1 sa).2
    have ra' := (chart.space _).mp (typed full.graphs.1 sa').2
    exact fun _ => iff_of_false (fun h => ja (typed ra.family h).1)
      (fun h => ja (typed ra'.family h).1)
  exact ⟨s',A',B',gs,word,sa',sb',low,
    ⟨fun m n free => (one.1 _ _ free).trans (ai.links m n),
     fun m n free => (one.2 _ _ free).trans (aj.links m n)⟩,
    fun m n b mb inc free => (bi.links m n).symm.trans (two m n b mb inc free)⟩

theorem FreeCodes.cover (H : ZF V) (hw : omega w) (ha : ord a)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (rp : Representatives w a L W i p₂ r) (tp : Representatives w a L W j e₂ t)
    (fi : FibreInjection w a L W i f)
    (desc : ∀ u m, val f u m ↔ ∃ b, val q₂ u b ∧ val r b m)
    (spec : FreeCodes w k i j c₃ r f t c₀ p₀ q₀ p u v V₀ V₁ P) :
    ∀ x, maps x w w → ∃ q, q ∈ P ∧ val u q x := by
  intro x gx
  obtain ⟨b,xb⟩ := total prod.fst gx
  obtain ⟨y,xy⟩ := total prod.snd gx
  obtain ⟨l,bl⟩ := total prod.fst (typed prod.fst xb).2
  obtain ⟨h,bh⟩ := total prod.snd (typed prod.fst xb).2
  obtain ⟨D,ld⟩ := total chart.fn (typed prod.fst bl).2
  obtain ⟨T,ht⟩ := total chart.fn (typed prod.snd bh).2
  obtain ⟨Y,yy⟩ := total chart.fn (typed prod.snd xy).2
  obtain ⟨s,A,B,sa,sb,one,two⟩ := full.coverFreeWing H chart ki ij ia wing mid rp tp fi desc
    ((chart.space _).mp (typed chart.fn ld).2) T
  obtain ⟨d,dw,empty⟩ := hw.1.1
  obtain ⟨s',A',B',gs,_,sa',sb',ok⟩ := full.reprefixFree H ha chart ki ij ia sa sb one two dw
    (typed chart.fn yy).2 (fun q _ _ _ _ _ qd => (empty q qd).elim)
  obtain ⟨q,qx,qs⟩ := prod.pair _ _ gx gs
  exact ⟨q,(spec _).mpr ⟨(typed prod.fst qx).1,x,s',b,y,l,h,D,T,Y,A',B',qx,qs,xb,xy,bl,bh,
    ld,ht,yy,sa',sb',ok⟩,qx⟩

theorem FreeCodes.left (H : ZF V) (hw : omega w) (ha : ord a)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (rp : Representatives w a L W i p₂ r) (tp : Representatives w a L W j e₂ t)
    (fi : FibreInjection w a L W i f)
    (desc : ∀ u m, val f u m ↔ ∃ b, val q₂ u b ∧ val r b m)
    (spec : FreeCodes w k i j c₃ r f t c₀ p₀ q₀ p u v V₀ V₁ P) :
    Spread w u P := by
  intro q x d qp qx dw
  obtain ⟨_,_,s,b,y,l,h,D,T,Y,A,B,qx₀,qs,xb,xy,bl,bh,ld,ht,yy,sa,sb,low,one,two⟩ :=
    (spec q).mp qp
  cases unique prod.fst qx qx₀
  obtain ⟨m,mw,open'⟩ := full.reopenFreeWing H hw num bank chart ki ij ia wing mid rp tp fi desc dw
  obtain ⟨g,gw,mg,dg⟩ := jointLength H hw mw dw
  refine ⟨g,gw,?_⟩
  intro x' gx' xx
  obtain ⟨b',xb'⟩ := total prod.fst gx'
  obtain ⟨y',xy'⟩ := total prod.snd gx'
  obtain ⟨l',bl'⟩ := total prod.fst (typed prod.fst xb').2
  obtain ⟨h',bh'⟩ := total prod.snd (typed prod.fst xb').2
  obtain ⟨D',ld'⟩ := total chart.fn (typed prod.fst bl').2
  obtain ⟨T',ht'⟩ := total chart.fn (typed prod.snd bh').2
  obtain ⟨Y',yy'⟩ := total chart.fn (typed prod.snd xy').2
  obtain ⟨bb,word⟩ := (prod.prefixEq _ _ _ _ _ _ _ xb xy xb' xy' gw).mp xx
  obtain ⟨ll,hh⟩ := (prod.prefixEq _ _ _ _ _ _ _ bl bh bl' bh' mw).mp (bb.cut mg)
  have dx := (typed chart.fn ld').2
  have tx := (typed chart.fn ht').2
  have yx := (typed chart.fn yy').2
  obtain ⟨s',A',B',_,ss,sa',sb',one',two'⟩ := open' s D T A B D' T' sa sb
    ((chart.space _).mp (typed chart.fn ld).2) ((chart.space _).mp (typed chart.fn ht).2)
    ((chart.space _).mp dx) ((chart.space _).mp tx) one two
    ((chart.openCylinder H hw num bank ld dx m).mpr ⟨l',ld',ll⟩)
    ((chart.openCylinder H hw num bank ht tx m).mpr ⟨h',ht',hh⟩)
  have ax := (typed full.graphs.1 sa).2
  have ny := (chart.openCylinder H hw num bank yy yx d).mpr ⟨y',yy',word.cut dg⟩
  obtain ⟨U,ux,pre,near⟩ := chart.nearHybrid H ha bank (ha.1 _ ia _ (succMem ki)) ax yx low.symm ny
  have na := (full.keep _ _ _ _ _ _ _ sa' sb' sa sb dw ss.symm).1
  obtain ⟨s₂,A₂,B₂,gs,eq,sa₂,sb₂,low₂,free⟩ :=
    full.reprefixFree H ha chart ki ij ia sa' sb' one' two' dw ux
      (na.via bank ((chart.space _).mp ax) near)
  obtain ⟨q',qx',qs'⟩ := prod.pair _ _ gx' gs
  exact ⟨q',(spec _).mpr ⟨(typed prod.fst qx').1,x',s₂,b',y',l',h',D',T',Y',A₂,B₂,
    qx',qs',xb',xy',bl',bh',ld',ht',yy',sa₂,sb₂,pre.trans low₂,free⟩,qx',
    (prod.prefixEq _ _ _ _ _ _ _ qx qs qx' qs' dw).mpr ⟨xx.cut dg,ss.trans eq⟩⟩

#print axioms OpenTypedChart.reprefixFree
#print axioms FreeCodes.cover
#print axioms FreeCodes.left
end IU4102.Native
