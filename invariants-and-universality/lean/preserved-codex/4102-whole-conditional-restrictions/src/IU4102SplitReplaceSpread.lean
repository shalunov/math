import IU4102SplitReplace
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o e N X p u v k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁
  h f g P r s x y t D T Y Z A B D' T' Y' Z' d : V}
variable {s' y' : V}

/-- Paste a single nearby split row into a nearby outside diagram. -/
theorem OffSplit.paste (H : ZF V) (chart : PhysicalChart w a I z o N X p)
    (ka : k ∈ a) (dx : D' ∈ X) (yx : Y' ∈ X)
    (off : OffSplit k D Y) (nd : Near w I z o N d D D') (ny : Near w I z o N d Y Y') :
    ∃ A, A ∈ X ∧ OffSplit k D' A ∧ SameSplit k Y' A ∧ Near w I z o N d Y A := by
  have rd := (chart.space _).mp dx
  have ry := (chart.space _).mp yx
  obtain ⟨S,ks⟩ := total ry.family ka
  obtain ⟨A,make⟩ := changeAtExists H rd.family k S
  have ch := (make A).mpr rfl
  have fit : EntryFits w k S := ⟨ry.base _ _ ks,fun ⟨i,ik⟩ =>
    ry.successor _ _ _ ks ik,ry.limit _ _ ks⟩
  have off' : OffSplit k D' A := fun _ ne => ch.elsewhere rd ne
  have same : SameSplit k Y' A := by
    intro g
    have as' := (ch.2 k S).mpr ⟨ka,.inl ⟨rfl,rfl⟩⟩
    exact ⟨fun kg => unique ry.family ks kg ▸ as',fun kg => unique ch.1 as' kg ▸ ks⟩
  refine ⟨A,(chart.space _).mpr (changeAtTyped rd fit ch),off',same,?_⟩
  intro l r m n b c ld pos mb mc
  by_cases rk : r = k
  · subst r
    exact ny _ _ _ _ _ _ ld pos mb ((relReplace same _ _).mpr mc)
  exact nd _ _ _ _ _ _ ld pos ((relReplace (off _ rk) _ _).mpr mb)
    ((relReplace (off' _ rk) _ _).mpr mc)

theorem TypedPair.pasteSplit (H : ZF V) (ki : succ k i) (ij : succ i j)
    (outside : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D T)
    (inside : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ Y Z)
    (da : OffSplit k D A) (tb : OffSplit k T B)
    (ya : SameSplit k Y A) (zb : SameSplit k Z B) :
    TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ A B := by
  have ik : i ≠ k := by intro eq; subst i; exact noSelfMem H k (succMem ki)
  have jk : j ≠ k := by intro eq; subst j; exact asymm H (succMem ki) (succMem ij)
  have di : SameSplit i D A := da i ik
  have ti : SameSplit i T B := tb i ik
  have dj : SameSplit j D A := da j jk
  have tj : SameSplit j T B := tb j jk
  obtain ⟨low,_,left,right,cross,top,top'⟩ := outside
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro r rk f
    have ne : r ≠ k := fun eq => noSelfMem H k (eq ▸ rk)
    exact (da _ ne f).symm.trans ((low _ rk f).trans (tb _ ne f))
  · exact fun m n h x => (relReplace ya _ _).symm.trans
      ((inside.2.1 m n h x).trans (relReplace zb _ _))
  · exact fun m n r g h => (di.links m r).symm.trans ((left _ _ _ g h).trans (di.links n r))
  · exact fun m n r g h => (ti.links m r).symm.trans ((right _ _ _ g h).trans (ti.links n r))
  · exact fun m n r t g h => (di.links m r).symm.trans ((cross _ _ _ _ g h).trans (ti.links n t))
  · exact fun m n r g h => (dj.links m r).symm.trans ((top _ _ _ g h).trans (dj.links n r))
  exact fun m n r g h => (tj.links m r).symm.trans ((top' _ _ _ g h).trans (tj.links n r))

theorem OpenTypedChart.pasteSplit (H : ZF V)
    (chart : PhysicalChart w a I z o N X p)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (sd : val V₀ s D) (st : val V₁ s T) (yy : val V₀ y Y) (yz : val V₁ y Z)
    (od : OffSplit k D Y) (ot : OffSplit k T Z)
    (sd' : val V₀ s' D') (st' : val V₁ s' T') (yy' : val V₀ y' Y') (yz' : val V₁ y' Z')
    (dw : d ∈ w) (ss : SameWord s s' d) (word : SameWord y y' d) :
    ∃ l A B, maps l w w ∧ val V₀ l A ∧ val V₁ l B ∧ SameWord y l d ∧
      OffSplit k D' A ∧ OffSplit k T' B ∧ SameSplit k Y' A ∧ SameSplit k Z' B := by
  obtain ⟨nd,nt⟩ := full.keep _ _ _ _ _ _ _ sd st sd' st' dw ss
  obtain ⟨ny,nz⟩ := full.keep _ _ _ _ _ _ _ yy yz yy' yz' dw word
  obtain ⟨dx,tx,outside⟩ := (full.exactRange _ _).mp ⟨_,sd',st'⟩
  obtain ⟨yx,zx,inside⟩ := (full.exactRange _ _).mp ⟨_,yy',yz'⟩
  obtain ⟨A,ax,da,ya,na⟩ := od.paste H chart ka dx yx nd ny
  obtain ⟨B,bx,tb,zb,nb⟩ := ot.paste H chart ka tx zx nt nz
  have ok := outside.pasteSplit H ki ij inside da tb ya zb
  obtain ⟨l,gl,eq,la,lb⟩ := full.reopen _ _ _ _ _ _ yy yz ax bx ok dw na nb
  exact ⟨l,A,B,gl,la,lb,eq,da,tb,ya,zb⟩

theorem ReplaceCodes.left (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ka : k ∈ a) (prod : StreamProduct w u v)
    (spec : ReplaceCodes w I z o k h f V₀ V₁ u v P)
    (ki : succ k i) (ij : succ i j) (mid : SharedLabels w a L W k c₀ True)
    (gh : WingLabels w c₃ c₀ f g h) (gf : maps f w w) (fi : inj f) : Spread w u P := by
  obtain ⟨Q,tie⟩ := tieDomain H w I z o k h f V₀ V₁ u v
  have shift := tie.leftAtSplit H hw num bank chart full ka prod ki ij mid gh gf fi
  intro t r d tp tr dw
  obtain ⟨_,_,s,x,y,D,T,Y,Z,tr',ty,rs,rx,sd,st,yy,yz,od,ot,labels⟩ := (spec _).mp tp
  cases unique prod.fst tr tr'
  obtain ⟨q,qx,qy⟩ := prod.pair _ _ (typed prod.snd rx).2 (typed prod.snd ty).2
  have live := (tie _).mpr ⟨(typed prod.fst qx).1,x,y,Y,Z,qx,qy,yy,yz,labels⟩
  obtain ⟨l,lw,move⟩ := shift _ _ _ live qx dw
  obtain ⟨b,bw,lb,db⟩ := jointLength H hw lw dw
  refine ⟨b,bw,?_⟩
  intro r' gr rr
  obtain ⟨s',rs'⟩ := total prod.fst gr
  obtain ⟨x',rx'⟩ := total prod.snd gr
  obtain ⟨ss,xx⟩ := (prod.prefixEq _ _ _ _ _ _ _ rs rx rs' rx' bw).mp rr
  obtain ⟨q',live',qx',qq⟩ := move x' (typed prod.snd rx').2 (xx.cut lb)
  obtain ⟨_,_,y',Y',Z',qx'',qy',yy',yz',read,read'⟩ := (tie _).mp live'
  cases unique prod.fst qx' qx''
  have word := ((prod.prefixEq _ _ _ _ _ _ _ qx qy qx' qy' dw).mp qq).2
  obtain ⟨D',sd'⟩ := total full.graphs.1 (typed prod.fst rs').2
  obtain ⟨T',st'⟩ := total full.graphs.2 (typed prod.fst rs').2
  obtain ⟨m,A,B,gm,ma,mb,ym,da,tb,ya,zb⟩ :=
    full.pasteSplit H chart ka ki ij sd st yy yz od ot sd' st' yy' yz' dw (ss.cut db) word
  obtain ⟨t',tr₂,tm⟩ := prod.pair _ _ gr gm
  exact ⟨t',(spec _).mpr ⟨(typed prod.fst tr₂).1,r',s',x',m,D',T',A,B,tr₂,tm,rs',rx',sd',st',
    ma,mb,da,tb,read.transfer ya,read'.transfer zb⟩,tr₂,
    (prod.prefixEq _ _ _ _ _ _ _ tr ty tr₂ tm dw).mpr ⟨rr.cut db,ym⟩⟩

theorem ReplaceCodes.right (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ka : k ∈ a) (prod : StreamProduct w u v)
    (spec : ReplaceCodes w I z o k h f V₀ V₁ u v P)
    (ki : succ k i) (ij : succ i j)
    (gh : WingLabels w c₃ c₀ f g h) (gf : maps f w w) (fi : inj f)
    (fg : ApartRows f g) : Spread w v P := by
  obtain ⟨Q,tie⟩ := tieDomain H w I z o k h f V₀ V₁ u v
  have shift := tie.rightAtSplit H hw num bank chart full ka prod gh gf fi fg
  intro t y d tp ty dw
  obtain ⟨_,r,s,x,_,D,T,Y,Z,tr,ty',rs,rx,sd,st,yy,yz,od,ot,labels⟩ := (spec _).mp tp
  cases unique prod.snd ty ty'
  obtain ⟨q,qx,qy⟩ := prod.pair _ _ (typed prod.snd rx).2 (typed prod.snd ty).2
  have live := (tie _).mpr ⟨(typed prod.fst qx).1,x,y,Y,Z,qx,qy,yy,yz,labels⟩
  obtain ⟨l,lw,move⟩ := shift _ _ _ live qy dw
  obtain ⟨b,bw,lb,db⟩ := jointLength H hw lw dw
  refine ⟨b,bw,?_⟩
  intro y' gy word
  obtain ⟨q',live',qy',qq⟩ := move y' gy (word.cut lb)
  obtain ⟨_,x',_,Y',Z',qx',qy'',yy',yz',labels'⟩ := (tie _).mp live'
  cases unique prod.snd qy' qy''
  have xx := ((prod.prefixEq _ _ _ _ _ _ _ qx qy qx' qy' dw).mp qq).1
  obtain ⟨m,A,B,gm,ma,mb,sm,ya,zb,_⟩ :=
    full.pasteSplit H chart ka ki ij yy yz sd st od.symm ot.symm yy' yz' sd st dw
      (word.cut db) (SameWord.refl s d)
  obtain ⟨r',rm,rx'⟩ := prod.pair _ _ gm (typed prod.fst qx').2
  obtain ⟨t',tr',ty₂⟩ := prod.pair _ _ (typed prod.fst rm).1 gy
  have rr := (prod.prefixEq _ _ _ _ _ _ _ rs rx rm rx' dw).mpr ⟨sm,xx⟩
  exact ⟨t',(spec _).mpr ⟨(typed prod.fst tr').1,r',m,x',y',A,B,Y',Z',tr',ty₂,rm,rx',ma,mb,yy',yz',
    ya.symm,zb.symm,labels'⟩,ty₂,(prod.prefixEq _ _ _ _ _ _ _ tr ty tr' ty₂ dw).mpr ⟨rr,word.cut db⟩⟩

/-- One generic pair (s,x) permits replacement of both split rows in
the typed chart named by s, using the single stream x. -/
theorem OpenTypedChart.replaceTests (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (ad : AD w)
    (chart : PhysicalChart w a I z o N X p)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ka : k ∈ a) (prod : StreamProduct w u v)
    (ki : succ k i) (ij : succ i j) (mid : SharedLabels w a L W k c₀ True)
    (gh : WingLabels w c₃ c₀ f g h) (gf : maps f w w) (fi : inj f)
    (fg : ApartRows f g) (tests : RealTests w A) :
    ∃ B, RealTests w B ∧ ∀ r s x D T, val u r s → val v r x → val V₀ s D → val V₁ s T →
      Passes w B r → ∃ y Y Z, Passes w A y ∧ val V₀ y Y ∧ val V₁ y Z ∧
        OffSplit k D Y ∧ OffSplit k T Z ∧ LabelRead w I z o k h Y x ∧ LabelRead w I z o k f Z x := by
  obtain ⟨P,spec⟩ := replaceCodes H w I z o k h f V₀ V₁ u v
  have cl := spec.closed H hw num bank chart full ka prod gh.labels gf
  have cover := spec.cover H hw num chart full ka prod ki ij mid gh gf
  have left := spec.left H hw num bank chart full ka prod ki ij mid gh gf fi
  have right := spec.right H hw num bank chart full ka prod ki ij gh gf fi fg
  obtain ⟨B,gb,get⟩ := prod.spreadTests H hw ad cl cover left right tests
  refine ⟨B,gb,?_⟩
  intro r s x D T rs rx sd st pass
  obtain ⟨t,y,tp,tr,ty,hit⟩ := get _ (typed prod.fst rs).1 pass
  obtain ⟨Y,yy⟩ := total full.graphs.1 (typed prod.snd ty).2
  obtain ⟨Z,yz⟩ := total full.graphs.2 (typed prod.snd ty).2
  exact ⟨y,Y,Z,hit,yy,yz,spec.read prod full.graphs tp tr ty rs rx sd st yy yz⟩

#print axioms OpenTypedChart.pasteSplit
#print axioms ReplaceCodes.left
#print axioms ReplaceCodes.right
#print axioms OpenTypedChart.replaceTests
end IU4102.Native
