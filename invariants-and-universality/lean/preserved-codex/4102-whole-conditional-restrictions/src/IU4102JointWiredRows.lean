import IU4102RetainOtherRows
import IU4102PhysicalPullback
import IU4102DualPattern
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N e k u v f g h q p r s t x y b d j m n i P Q R A B C X L : V}
variable {c₀ c₁ c₃ c₄ h₀ h₁ f₂ g₀ g₁ g₂ q₀ q₁ q₂ l S T D D₀ D₁ D₂ : V}

/-- Project a single real tape along an injection of its coordinates. -/
structure CoordProjection (w f P : V) : Prop where
  slots : maps f w w
  single : inj f
  op : OpenParam w P
  read : ∀ t x, val P t x ↔ maps t w w ∧ ReadCoordinates w f t x

theorem coordProjection (H : ZF V) (hw : omega w) (gf : maps f w w) (fi : inj f) :
    ∃ P, CoordProjection w f P := by
  obtain ⟨P,op,read⟩ := coordinateProjection H hw gf fi
  exact ⟨P,gf,fi,op,read⟩

/-- Copy the first projection from t into s, leaving all projections
with disjoint coordinates unchanged. -/
theorem CoordProjection.merge (H : ZF V) (p' : CoordProjection w f P)
    (tx : val P t x) (gs : maps s w w) (same : SameWord t s d) :
    ∃ r, val P r x ∧ SameWord t r d ∧
      ∀ g Q y, CoordProjection w g Q → ApartRows f g → val Q s y → val Q r y := by
  obtain ⟨_,gx,read⟩ := (p'.read t x).mp tx
  obtain ⟨r,gr,put⟩ := restoreValue H p'.slots p'.single gs gx
  have hit (i j : V) (ij : val f i j) (b : V) : val x i b ↔ val r j b := by
    refine ⟨fun ib => (put _ _).mpr ⟨(typed p'.slots ij).2,.inl ⟨i,ij,ib⟩⟩,?_⟩
    intro jb
    rcases ((put _ _).mp jb).2 with ⟨n,nj,nb⟩|⟨no,_⟩
    · exact p'.single _ _ _ nj ij ▸ nb
    exact (no ⟨i,ij⟩).elim
  have miss (j b : V) (no : ¬ ∃ i, val f i j) : val s j b ↔ val r j b := by
    refine ⟨fun jb => (put _ _).mpr ⟨(typed gs jb).1,.inr ⟨no,jb⟩⟩,?_⟩
    exact fun jb => (((put _ _).mp jb).2.resolve_left fun ⟨i,ij,_⟩ => no ⟨i,ij⟩).2
  refine ⟨r,(p'.read r x).mpr ⟨gr,gx,hit⟩,?_,?_⟩
  · intro j b jd
    by_cases ok : ∃ i, val f i j
    · obtain ⟨i,ij⟩ := ok
      exact (read i j ij b).symm.trans (hit i j ij b)
    exact (same j b jd).trans (miss j b ok)
  intro g Q y q' apart sy
  obtain ⟨_,gy,ry⟩ := (q'.read _ _).mp sy
  refine (q'.read _ _).mpr ⟨gr,gy,?_⟩
  exact fun i j ij b => (ry i j ij b).trans (miss j b fun ⟨n,nj⟩ => apart n i j nj ij)

/-- A single open parameter with the indicated two projections. -/
structure CombinedParam (w u v P Q R : V) : Prop where
  op : OpenParam w R
  read : ∀ t s, val R t s ↔ maps t w w ∧
    ∃ x y, val P t x ∧ val Q t y ∧ val u s x ∧ val v s y

theorem OpenParam.combineOfMerge (H : ZF V) (hw : omega w) (prod : StreamProduct w u v)
    (op : OpenParam w P) (oq : OpenParam w Q)
    (merge : ∀ t s x y d, val P t x → val Q s y → SameWord t s d →
      ∃ r, val P r x ∧ val Q r y ∧ SameWord t r d) :
    ∃ R, CombinedParam w u v P Q R := by
  obtain ⟨R,gr,read⟩ := prod.combine H hw op.fn oq.fn
  refine ⟨R,⟨gr,?_,?_⟩,read⟩
  · intro t s d ts dw
    obtain ⟨_,x,y,tx,ty,sx,sy⟩ := (read _ _).mp ts
    obtain ⟨m,mw,left⟩ := op.continuous _ _ _ tx dw
    obtain ⟨n,nw,right⟩ := oq.continuous _ _ _ ty dw
    obtain ⟨b,bw,mb,nb⟩ := jointLength H hw mw nw
    refine ⟨b,bw,?_⟩
    intro t' s' ts' same
    obtain ⟨_,x',y',tx',ty',sx',sy'⟩ := (read _ _).mp ts'
    exact (prod.prefixEq _ _ _ _ _ _ _ sx sy sx' sy' dw).mpr
      ⟨left _ _ tx' (same.cut mb),right _ _ ty' (same.cut nb)⟩
  intro t s d ts dw
  obtain ⟨_,x,y,tx,ty,sx,sy⟩ := (read _ _).mp ts
  obtain ⟨m,mw,left⟩ := op.openMap _ _ _ tx dw
  obtain ⟨n,nw,right⟩ := oq.openMap _ _ _ ty dw
  obtain ⟨b,bw,mb,nb⟩ := jointLength H hw mw nw
  refine ⟨b,bw,?_⟩
  intro s' gs same
  obtain ⟨x',sx'⟩ := total prod.fst gs
  obtain ⟨y',sy'⟩ := total prod.snd gs
  obtain ⟨xx,yy⟩ := (prod.prefixEq _ _ _ _ _ _ _ sx sy sx' sy' bw).mp same
  obtain ⟨t₀,tx',tt₀⟩ := left _ (typed prod.fst sx').2 (xx.cut mb)
  obtain ⟨t₁,ty',tt₁⟩ := right _ (typed prod.snd sy').2 (yy.cut nb)
  obtain ⟨r,rx,ry,tr⟩ := merge _ _ _ _ _ tx' ty' (tt₀.symm.trans tt₁)
  exact ⟨r,(read _ _).mpr ⟨(typed op.fn rx).1,x',y',rx,ry,sx',sy'⟩,tt₀.trans tr⟩

theorem CoordProjection.pair (H : ZF V) (hw : omega w) (prod : StreamProduct w u v)
    (p' : CoordProjection w f P) (q' : CoordProjection w g Q) (apart : ApartRows f g) :
    ∃ R, CombinedParam w u v P Q R := by
  apply p'.op.combineOfMerge H hw prod q'.op
  intro t s x y d tx sy same
  obtain ⟨r,rx,tr,keep⟩ := p'.merge H tx (typed q'.op.fn sy).1 same
  exact ⟨r,rx,keep _ _ _ q' apart sy,tr⟩

theorem CoordProjection.triple (H : ZF V) (hw : omega w) (prod : StreamProduct w u v)
    (p' : CoordProjection w f P) (q' : CoordProjection w g Q) (r' : CoordProjection w h R)
    (fg : ApartRows f g) (fh : ApartRows f h) (gh : ApartRows g h) :
    ∃ A B, CombinedParam w u v Q R A ∧ CombinedParam w u v P A B := by
  obtain ⟨A,pa⟩ := q'.pair H hw prod r' gh
  refine ⟨A,?_⟩
  suffices ∃ B, CombinedParam w u v P A B from
    this.elim fun B pb => ⟨B,pa,pb⟩
  apply p'.op.combineOfMerge H hw prod pa.op
  intro t s x y d tx sy same
  obtain ⟨gs,b,c,sb,sc,yb,yc⟩ := (pa.read _ _).mp sy
  obtain ⟨r,rx,tr,keep⟩ := p'.merge H tx gs same
  exact ⟨r,rx,(pa.read _ _).mpr ⟨(typed p'.op.fn rx).1,b,c,
    keep _ _ _ q' fg sb,keep _ _ _ r' fh sc,yb,yc⟩,tr⟩

/-- The first coordinate supply is common to all three tapes. The
remaining supplies are pairwise disjoint and disjoint from the first. -/
theorem fourCoordinateRows (H : ZF V) (hw : omega w) (ad : AD w) :
    ∃ f g₀ g₁ g₂, ThreeInjections w f g₀ g₁ ∧ ThreeInjections w f g₀ g₂ ∧
      ThreeInjections w f g₁ g₂ := by
  obtain ⟨f,g₀,g,col⟩ := threeInjections H hw ad
  obtain ⟨g₁,g₂,gg₁,gg₂,gi₁,gi₂,apart,in₁,in₂⟩ := splitRows H hw ad col.third col.i₂
  have sub' {p q : V} (pq : ApartRows p g)
      (incl : ∀ i j, val q i j → ∃ n, val g n j) : ApartRows p q := by
    intro i n j ij nj
    obtain ⟨m,mj⟩ := incl _ _ nj
    exact pq i m j ij mj
  exact ⟨f,g₀,g₁,g₂,
    ⟨col.first,col.second,gg₁,col.i₀,col.i₁,gi₁,col.sep₀₁,sub' col.sep₀₂ in₁,sub' col.sep₁₂ in₁⟩,
    ⟨col.first,col.second,gg₂,col.i₀,col.i₁,gi₂,col.sep₀₁,sub' col.sep₀₂ in₂,sub' col.sep₁₂ in₂⟩,
    ⟨col.first,gg₁,gg₂,col.i₀,gi₁,gi₂,sub' col.sep₀₂ in₁,sub' col.sep₀₂ in₂,apart⟩⟩

structure ExactWire (w I z o N k h f g q : V) : Prop where
  slots : maps q w w
  single : inj q
  read : ∀ i b, val q i b ↔ i ∈ w ∧ RouteSlot w I z o N k h f g i b

/-- Keep the literal graph of the slot router, including its fallback
to g on every coordinate which carries no label. -/
theorem wireSlotsExact (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (gh : maps h w w) (hi : inj h)
    (gf : maps f w w) (fi : inj f) (gg : maps g w w) (gi : inj g)
    (apart : ApartRows f g) (k : V) : ∃ q, ExactWire w I z o N k h f g q := by
  obtain ⟨q,gq,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (RouteSlot w I z o N k h f g) (routeSlotF 2 3 4 5 6 7 8 9 10 1 0)
    (push w (push I (push z (push o (push N (push k (push h (push f (fun _ => g)))))))))
    (by intros; simp only [routeSlotS,push]) (by
      intro i iw
      by_cases found : ∃ j, LabelWire w I z o N k h i j
      · obtain ⟨j,wire⟩ := found
        have jw : j ∈ w := by
          obtain ⟨_,_,_,_,_,key⟩ := wire
          exact key.1
        obtain ⟨b,jb⟩ := total gf jw
        refine ⟨b,(typed gf jb).2,fun v => ⟨?_,fun eq => .inl ⟨j,wire,eq.symm ▸ jb⟩⟩⟩
        rintro (⟨l,key,lv⟩|⟨no,_⟩)
        · exact unique gf ((key.single H hw num bank gh wire) ▸ lv) jb
        exact (no ⟨j,wire⟩).elim
      obtain ⟨b,ib⟩ := total gg iw
      exact ⟨b,(typed gg ib).2,fun v => ⟨fun ok => unique gg
        (ok.resolve_left fun ⟨j,wire,_⟩ => found ⟨j,wire⟩).2 ib,fun eq => .inr ⟨found,eq.symm ▸ ib⟩⟩⟩)
  refine ⟨q,gq,?_,read⟩
  intro i j b ib jb
  rcases ((read i b).mp ib).2 with ⟨m,left,mb⟩|⟨_,ib'⟩ <;>
    rcases ((read j b).mp jb).2 with ⟨n,right,nb⟩|⟨_,jb'⟩
  · exact left.inject H hw num bank hi ((fi n m b nb mb) ▸ right)
  · exact (apart m j b mb jb').elim
  · exact (apart n i b nb ib').elim
  exact gi i j b ib' jb'

theorem ExactWire.apart (num : PairNumbering w I z o) (col : ThreeInjections w f g₀ g₁)
    (labels : ApartRows h₀ h₁) (left : ExactWire w I z o N k h₀ f g₀ q₀)
    (right : ExactWire w I z o N k h₁ f g₁ q₁) : ApartRows q₀ q₁ := by
  intro i j b ib jb
  rcases ((left.read i b).mp ib).2 with ⟨m,wire,mb⟩|⟨_,ib'⟩ <;>
    rcases ((right.read j b).mp jb).2 with ⟨n,wire',nb⟩|⟨_,jb'⟩
  · cases col.i₀ m n b mb nb
    obtain ⟨u,r,x,_,ux,mx⟩ := wire
    obtain ⟨v,s,y,_,vy,my⟩ := wire'
    cases (num.unique m x r y s mx.2.1 my.2.1).1
    exact labels u v x ux vy
  · exact col.sep₀₂ m j b mb jb'
  · exact col.sep₀₁ n i b nb ib'
  exact col.sep₁₂ i j b ib' jb'

def WiredRead (w I z o N k h S P X Q : V) : Prop :=
  ∀ t y x r, val P t y → val X t x → val Q t r →
    FixedHead w y S r r ∧ AlignedDigits w I z o N k h r x ∧
      ∀ i, (¬ ∃ j, LabelWire w I z o N k h i j) → ∀ d, val y i d ↔ val r i d

theorem ExactWire.wiredRead (bank : ColumnBank w a I z o e N)
    (off : OffRank w I z o N k S) (wire : ExactWire w I z o N k h f g q)
    (pg : CoordProjection w g P) (px : CoordProjection w f X) (pq : CoordProjection w q Q) :
    WiredRead w I z o N k h S P X Q := by
  intro t y x r ty tx tr
  obtain ⟨_,gy,ry⟩ := (pg.read _ _).mp ty
  obtain ⟨_,_,rx⟩ := (px.read _ _).mp tx
  obtain ⟨_,gr,rr⟩ := (pq.read _ _).mp tr
  have keep (i : V) (no : ¬ ∃ j, LabelWire w I z o N k h i j) (d : V) :
      val y i d ↔ val r i d := by
    by_cases iw : i ∈ w
    · obtain ⟨b,ib⟩ := total pg.slots iw
      exact (ry i b ib d).trans (rr i b ((wire.read _ _).mpr ⟨iw,.inr ⟨no,ib⟩⟩) d).symm
    exact iff_of_false (fun id' => iw (typed gy id').1) (fun id' => iw (typed gr id').1)
  refine ⟨⟨gr,?_⟩,?_,keep⟩
  · intro i d
    by_cases ins : i ∈ S
    · have no : ¬ ∃ j, LabelWire w I z o N k h i j := by
        rintro ⟨_,m,n,_,pos,_⟩
        exact (off k i m n pos).mp ins rfl
      simp only [ins,keep i no d,true_and,not_true_eq_false,false_and,or_false]
    simp only [ins,false_and,not_false_eq_true,true_and,false_or]
  rintro i j ⟨m,n,b,pos,mb,key⟩ d
  obtain ⟨l,jl⟩ := total px.slots key.1
  have il := (wire.read i l).mpr ⟨(pos.extent bank).1,.inl ⟨j,⟨m,n,b,pos,mb,key⟩,jl⟩⟩
  exact (rr i l il d).trans (rx j l jl d).symm

/-- The four raw projections X, L, R, B and the three wired projections
l, r, b all have the same domain. Only the two wings are independent
after wiring. Each raw wing remains independent of X and B. -/
structure JointWiredRows (w I z o N k h₀ h₁ f₂ u v S X L R B l r b : V) : Prop where
  off : OffRank w I z o N k S
  opX : OpenParam w X
  opL : OpenParam w L
  opR : OpenParam w R
  opB : OpenParam w B
  opLeft : OpenParam w l
  opRight : OpenParam w r
  opMid : OpenParam w b
  left : WiredRead w I z o N k h₀ S L X l
  right : WiredRead w I z o N k h₁ S R X r
  mid : WiredRead w I z o N k f₂ S B X b
  lr : ∃ P, CombinedParam w u v l r P
  xlb : ∃ A P, CombinedParam w u v L B A ∧ CombinedParam w u v X A P
  xrb : ∃ A P, CombinedParam w u v R B A ∧ CombinedParam w u v X A P

theorem TripleLabels.jointWiredRows (H : ZF V) (hw : omega w) (ad : AD w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (prod : StreamProduct w u v) (labels : TripleLabels w c₀ c₁ c₃ c₄ f₂ g₀ g₁ h₀ h₁)
    (k : V) :
    ∃ S X L R B l r b, JointWiredRows w I z o N k h₀ h₁ f₂ u v S X L R B l r b := by
  obtain ⟨S,off⟩ := offRank H num bank k
  obtain ⟨f,g₀,g₁,g₂,lr,lb,rb⟩ := fourCoordinateRows H hw ad
  obtain ⟨q₀,left⟩ := wireSlotsExact H hw num bank labels.left.labels labels.left.inject
    lr.first lr.i₀ lr.second lr.i₁ lr.sep₀₁ k
  obtain ⟨q₁,right⟩ := wireSlotsExact H hw num bank labels.right.labels labels.right.inject
    lr.first lr.i₀ lr.third lr.i₂ lr.sep₀₂ k
  obtain ⟨q₂,mid⟩ := wireSlotsExact H hw num bank labels.colours.first labels.colours.i₀
    lb.first lb.i₀ lb.third lb.i₂ lb.sep₀₂ k
  obtain ⟨X,px⟩ := coordProjection H hw lr.first lr.i₀
  obtain ⟨L,pl⟩ := coordProjection H hw lr.second lr.i₁
  obtain ⟨R,pr⟩ := coordProjection H hw lr.third lr.i₂
  obtain ⟨B,pb⟩ := coordProjection H hw lb.third lb.i₂
  obtain ⟨l,ol⟩ := coordProjection H hw left.slots left.single
  obtain ⟨r,or'⟩ := coordProjection H hw right.slots right.single
  obtain ⟨b,ob⟩ := coordProjection H hw mid.slots mid.single
  exact ⟨S,X,L,R,B,l,r,b,off,px.op,pl.op,pr.op,pb.op,ol.op,or'.op,ob.op,
    left.wiredRead bank off pl px ol,right.wiredRead bank off pr px or',
    mid.wiredRead bank off pb px ob,
    ol.pair H hw prod or' (left.apart num lr labels.disjoint right),
    px.triple H hw prod pl pb lb.sep₀₁ lb.sep₀₂ lb.sep₁₂,
    px.triple H hw prod pr pb rb.sep₀₁ rb.sep₀₂ rb.sep₁₂⟩

theorem CombinedParam.run (p' : OpenParam w P) (q' : OpenParam w Q)
    (pq : CombinedParam w u v P Q R) (ts : val R t s) (tx : val P t x) (ty : val Q t y) :
    val u s x ∧ val v s y := by
  obtain ⟨_,x',y',tx',ty',sx,sy⟩ := (pq.read _ _).mp ts
  exact ⟨unique p'.fn tx' tx ▸ sx,unique q'.fn ty' ty ▸ sy⟩

/-- The paired test uses (l,r). The two nested tests use (X,(L,B))
and (X,(R,B)) with exactly the same X and B, respectively. -/
def JointWiredHit (w u v X L R B l r b D D₂ D₀ D₁ t : V) : Prop :=
  ∃ x y₀ y₁ y₂ z₀ z₁ z₂,
    val X t x ∧ val L t y₀ ∧ val R t y₁ ∧ val B t y₂ ∧
    val l t z₀ ∧ val r t z₁ ∧ val b t z₂ ∧
    (∃ s, val u s z₀ ∧ val v s z₁ ∧ Passes w D s) ∧ Passes w D₂ z₂ ∧
    (∃ p q, val u p x ∧ val v p q ∧ val u q y₀ ∧ val v q y₂ ∧ Passes w D₀ p) ∧
    (∃ p q, val u p x ∧ val v p q ∧ val u q y₁ ∧ val v q y₂ ∧ Passes w D₁ p)

theorem JointWiredRows.tests (H : ZF V) (hw : omega w)
    (rows : JointWiredRows w I z o N k h₀ h₁ f₂ u v S X L R B l r b)
    (pairTest : RealTests w D) (midTest : RealTests w D₂)
    (leftTest : RealTests w D₀) (rightTest : RealTests w D₁) :
    ∃ T, RealTests w T ∧ ∀ t, maps t w w → Passes w T t →
      JointWiredHit w u v X L R B l r b D D₂ D₀ D₁ t := by
  obtain ⟨P,pair'⟩ := rows.lr
  obtain ⟨A₀,P₀,lb,xlb⟩ := rows.xlb
  obtain ⟨A₁,P₁,rb,xrb⟩ := rows.xrb
  obtain ⟨M,gm,pm⟩ := intersectTests H hw pairTest midTest
  obtain ⟨W,gw,pw⟩ := intersectTests H hw leftTest rightTest
  obtain ⟨T₂,gt₂,run₂⟩ := doubleTests H hw gm pair'.op rows.opMid
  obtain ⟨T₃,gt₃,run₃⟩ := doubleTests H hw gw xlb.op xrb.op
  obtain ⟨T,gt,run⟩ := intersectTests H hw gt₂ gt₃
  refine ⟨T,gt,?_⟩
  intro t gt' ok
  obtain ⟨x,tx⟩ := total rows.opX.fn gt'
  obtain ⟨y₀,ty₀⟩ := total rows.opL.fn gt'
  obtain ⟨y₁,ty₁⟩ := total rows.opR.fn gt'
  obtain ⟨y₂,ty₂⟩ := total rows.opB.fn gt'
  obtain ⟨z₀,tz₀⟩ := total rows.opLeft.fn gt'
  obtain ⟨z₁,tz₁⟩ := total rows.opRight.fn gt'
  obtain ⟨z₂,tz₂⟩ := total rows.opMid.fn gt'
  obtain ⟨s,ts⟩ := total pair'.op.fn gt'
  obtain ⟨q₀,tq₀⟩ := total lb.op.fn gt'
  obtain ⟨q₁,tq₁⟩ := total rb.op.fn gt'
  obtain ⟨p₀,tp₀⟩ := total xlb.op.fn gt'
  obtain ⟨p₁,tp₁⟩ := total xrb.op.fn gt'
  obtain ⟨ok₂,ok₃⟩ := (run t).mp ok
  obtain ⟨ps,pz₂⟩ := run₂ _ _ _ ts tz₂ ok₂
  obtain ⟨pp₀,pp₁⟩ := run₃ _ _ _ tp₀ tp₁ ok₃
  obtain ⟨sz₀,sz₁⟩ := pair'.run rows.opLeft rows.opRight ts tz₀ tz₁
  obtain ⟨q₀y,q₀b⟩ := lb.run rows.opL rows.opB tq₀ ty₀ ty₂
  obtain ⟨q₁y,q₁b⟩ := rb.run rows.opR rows.opB tq₁ ty₁ ty₂
  obtain ⟨p₀x,p₀q⟩ := xlb.run rows.opX lb.op tp₀ tx tq₀
  obtain ⟨p₁x,p₁q⟩ := xrb.run rows.opX rb.op tp₁ tx tq₁
  exact ⟨x,y₀,y₁,y₂,z₀,z₁,z₂,tx,ty₀,ty₁,ty₂,tz₀,tz₁,tz₂,
    ⟨s,sz₀,sz₁,((pm _).mp ps).1⟩,((pm _).mp pz₂).2,
    ⟨p₀,q₀,p₀x,p₀q,q₀y,q₀b,((pw _).mp pp₀).1⟩,
    ⟨p₁,q₁,p₁x,p₁q,q₁y,q₁b,((pw _).mp pp₁).2⟩⟩

theorem JointWiredRows.realize (H : ZF V) (hw : omega w) (ad : AD w)
    (rows : JointWiredRows w I z o N k h₀ h₁ f₂ u v S X L R B l r b)
    (pairTest : RealTests w D) (midTest : RealTests w D₂)
    (leftTest : RealTests w D₀) (rightTest : RealTests w D₁) :
    ∃ t, maps t w w ∧ JointWiredHit w u v X L R B l r b D D₂ D₀ D₁ t := by
  obtain ⟨T,tests,run⟩ := rows.tests H hw pairTest midTest leftTest rightTest
  obtain ⟨t,gt,ok⟩ := passRealTests H hw ad tests
  exact ⟨t,gt,run _ gt ok⟩

#print axioms TripleLabels.jointWiredRows
#print axioms CombinedParam.run
#print axioms JointWiredRows.tests
#print axioms JointWiredRows.realize
#print axioms fourCoordinateRows
#print axioms wireSlotsExact
#print axioms ExactWire.apart
#print axioms ExactWire.wiredRead
#print axioms coordProjection
#print axioms CoordProjection.merge
#print axioms OpenParam.combineOfMerge
#print axioms CoordProjection.pair
#print axioms CoordProjection.triple
end IU4102.Native
