import IU4102PrefixCoupling
import IU4102FreeCodes
import IU4102FreeRewrite
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o N X p u v e k i j l c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁
  h U₀ U D₀ D₂ P Q D A B Z n b d x s t y g M F V₂ V₃ c₂ p₁ p₃ q₃ q₁ z₀ : V}
variable {priv₀ local₀ local₂ : Prop}
variable {r f r' : V}

set_option maxHeartbeats 1600000 in
theorem FreeCodes.right (H : ZF V) (hw : omega w) (ha : ord a)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (rep : Representatives w a L W i p₀ r')
    (spec : FreeCodes w k i j c₃ r f t c₀ p₀ q₀ p u v V₀ V₁ P) :
    Spread w v P := by
  have ka := ha.1 _ ia _ (succMem ki)
  intro q s d live qs dw
  obtain ⟨_,x,_,b,y,l,h,D,T,Y,A,B,qx,qs',xb,xy,bl,bh,ld,ht,yy,sa,sb,low,wing,centre⟩ :=
    (spec _).mp live
  cases unique prod.snd qs qs'
  have rd := (chart.space _).mp (typed chart.fn ld).2
  have rt := (chart.space _).mp (typed chart.fn ht).2
  have ra := (chart.space _).mp (typed full.graphs.1 sa).2
  have rb := (chart.space _).mp (typed full.graphs.2 sb).2
  obtain ⟨c,cw,step⟩ := centre.restore H hw num bank ki mid rep rt rb dw
  obtain ⟨m,mw,dm,cm⟩ := jointLength H hw dw cw
  refine ⟨m,mw,?_⟩
  intro s' gs word
  obtain ⟨A',sa'⟩ := total full.graphs.1 gs
  obtain ⟨B',sb'⟩ := total full.graphs.2 gs
  obtain ⟨ax,bx,seed⟩ := (full.exactRange _ _).mp ⟨s',sa',sb'⟩
  obtain ⟨na,_⟩ := full.keep _ _ _ _ _ _ _ sa sb sa' sb' dw (word.cut dm)
  obtain ⟨_,nb⟩ := full.keep _ _ _ _ _ _ _ sa sb sa' sb' cw (word.cut cm)
  obtain ⟨D',rd',nd,free⟩ := wing.restore H bank ki ij rd ra ((chart.space _).mp ax) na
  obtain ⟨T',rt',nt,free'⟩ := step B' ((chart.space _).mp bx) seed.2.2.2.1 nb
  obtain ⟨Y',yx',low',ny⟩ := chart.nearHybrid H ha bank ka (typed chart.fn yy).2 ax low na
  obtain ⟨l',ld',ll⟩ := (chart.openCylinder H hw num bank ld ((chart.space _).mpr rd') d).mp nd
  obtain ⟨h',ht',hh⟩ := (chart.openCylinder H hw num bank ht ((chart.space _).mpr rt') d).mp nt
  obtain ⟨y',yy',word'⟩ := (chart.openCylinder H hw num bank yy yx' d).mp ny
  obtain ⟨b',bl',bh'⟩ := prod.pair _ _ (typed chart.fn ld').1 (typed chart.fn ht').1
  obtain ⟨x',xb',xy'⟩ := prod.pair _ _ (typed prod.fst bl').1 (typed chart.fn yy').1
  obtain ⟨q',qx',qs'⟩ := prod.pair _ _ (typed prod.fst xb').1 gs
  have bb := (prod.prefixEq _ _ _ _ _ _ _ bl bh bl' bh' dw).mpr ⟨ll,hh⟩
  have xx := (prod.prefixEq _ _ _ _ _ _ _ xb xy xb' xy' dw).mpr ⟨bb,word'⟩
  exact ⟨q',(spec _).mpr ⟨(typed prod.fst qx').1,x',s',b',y',l',h',D',T',Y',A',B',qx',qs',
    xb',xy',bl',bh',ld',ht',yy',sa',sb',low'.symm,free,free'⟩,qs',
    (prod.prefixEq _ _ _ _ _ _ _ qx qs qx' qs' dw).mpr ⟨xx,word.cut dm⟩⟩

#print axioms FreeCodes.right
end IU4102.Native
