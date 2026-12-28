import IU4102PrefixCoupling
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o e N X p k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D₀ D₂ P u v : V}

/-- A change in the physical stream preserving d digits lifts to a
change of the coupled code preserving the same d digits. -/
theorem PrefixCoupling.spread (H : ZF V) (hw : omega w) (ha : ord a)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (prod : StreamProduct w u v) (chart : PhysicalChart w a I z o N X p)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (pc : PrefixCoupling w u v p k V₀ V₁ D₀ D₂ P)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j) : Spread w u P := by
  intro r x d rp rx dw
  obtain ⟨_,x₀,s,A,Y,Z,rx₀,rs,xa,sy,sz,low,left,right⟩ := (pc r).mp rp
  cases unique prod.fst rx rx₀
  refine ⟨d,dw,?_⟩
  intro x' gx' word
  obtain ⟨T,xt⟩ := total chart.fn gx'
  have tx := (typed chart.fn xt).2
  have near := (chart.openCylinder H hw num bank xa tx d).mpr ⟨x',xt,word⟩
  have yx := ((full.exactRange Y Z).mp ⟨s,sy,sz⟩).1
  obtain ⟨B,bx,tb,nb⟩ := chart.nearHybrid H ha bank ka yx tx low.symm near
  obtain ⟨s',Y',Z',gs',word',sy',sz',by',_,tailY,tailZ⟩ :=
    full.reprefix H ha chart ka ki ij sy sz dw bx nb
  obtain ⟨r',rx',rs'⟩ := prod.pair x' s' gx' gs'
  refine ⟨r',(pc r').mpr ?_,rx',(prod.prefixEq _ _ _ _ _ _ _ rx rs rx' rs' dw).mpr ⟨word,word'⟩⟩
  exact ⟨(typed prod.fst rx').1,x',s',T,Y',Z',rx',rs',xt,sy',sz',tb.trans by',
    fun f => (left f).trans (tailY k ka (noSelfMem H k) f),
    fun f => (right f).trans (tailZ k ka (noSelfMem H k) f)⟩

/-- Starting at the given typed pair, the empty input word allows any
physical stream as the first projection of a coupled code. -/
theorem PrefixCoupling.cover (H : ZF V) (hw : omega w) (ha : ord a)
    (prod : StreamProduct w u v) (chart : PhysicalChart w a I z o N X p)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (pc : PrefixCoupling w u v p k V₀ V₁ D₀ D₂ P)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j) (dx : D₀ ∈ X) (tx : D₂ ∈ X)
    (pair' : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂) :
    ∀ x, maps x w w → ∃ s, s ∈ P ∧ val u s x := by
  obtain ⟨s,sd,st⟩ := (full.exactRange D₀ D₂).mpr ⟨dx,tx,pair'⟩
  obtain ⟨d,dw,empty⟩ := hw.1.1
  intro x gx
  obtain ⟨A,xa⟩ := total chart.fn gx
  have near : Near w I z o N d D₀ A := fun q _ _ _ _ _ qd => (empty q qd).elim
  obtain ⟨s',Y,Z,gs',_,sy,sz,low,_,tailY,tailZ⟩ :=
    full.reprefix H ha chart ka ki ij sd st dw (typed chart.fn xa).2 near
  obtain ⟨r,rx,rs⟩ := prod.pair x s' gx gs'
  exact ⟨r,(pc r).mpr ⟨(typed prod.fst rx).1,x,s',A,Y,Z,rx,rs,xa,sy,sz,low,
    tailY k ka (noSelfMem H k),tailZ k ka (noSelfMem H k)⟩,rx⟩

#print axioms PrefixCoupling.spread
#print axioms PrefixCoupling.cover
end IU4102.Native
