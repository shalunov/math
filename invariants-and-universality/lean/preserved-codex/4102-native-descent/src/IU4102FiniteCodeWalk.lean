import IU4102DescendantInvariance
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def IndexedChild (L p k q : V) : Prop :=
  ∃ i x j y, pair p i x ∧ pair q j y ∧ CodeChild L i x k j y

def indexedChildF (L p k q : Nat) : F :=
  ex <| ex <| ex <| ex <| both (pairF (p+4) 3 2) <|
    both (pairF (q+4) 1 0) (codeChildF (L+4) 3 2 (k+4) 1 0)

theorem indexedChildS (s : Nat → V) (L p k q : Nat) :
    sat (indexedChildF L p k q) s ↔ IndexedChild (s L) (s p) (s k) (s q) := by
  simp only [indexedChildF,IndexedChild,exS,andS,pairS,codeChildS,push]

theorem indexedChildUnique (H : ZF V) {w a L C E Q p q r k : V}
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (hp : RankedCode C a p) (hq : IndexedChild L p k q) (hr : IndexedChild L p k r) : q = r := by
  obtain ⟨i,x,ia,cx,px⟩ := hp
  obtain ⟨i',x',j,y,px',qy,ex⟩ := hq
  obtain ⟨i'',x'',j',y',px'',ry,ex'⟩ := hr
  obtain ⟨e,e'⟩ := pairInj px' px
  obtain ⟨e'',e'''⟩ := pairInj px'' px
  subst i'; subst x'; subst i''; subst x''
  obtain ⟨e,e'⟩ := codeChildAtSlot H lad tw ia cx ex ex'
  subst j'; subst y'
  exact pairEq H qy ry

theorem indexedChildSlot (H : ZF V) {w a L C E Q p k q : V}
    (_lad : ladder w a L) (tw : tower w a L C E Q)
    (omegaSlots : ∀ i, le i a → lim i → ∀ n, LadderDomain L i n ↔ n ∈ w)
    (hp : RankedCode C a p) (h : IndexedChild L p k q) : k ∈ w := by
  obtain ⟨i,x,ia,cx,ip⟩ := hp
  obtain ⟨i',x',j,y,p',_,e⟩ := h
  obtain ⟨ii,xx⟩ := pairInj p' ip
  subst i'; subst x'
  rcases e with ⟨s,ky⟩|⟨l,kj,_⟩
  · exact (typed ((successorDiagramRow H tw ia s x).mp cx) ky).1
  · exact (omegaSlots i ia l k).mp ⟨j,kj⟩

def FiniteCodeWalk (w L U z root n word q : V) : Prop :=
  maps word n w ∧
  ∃ t F', succ n t ∧ maps F' t U ∧ val F' z root ∧ val F' n q ∧
    ∀ k l p r m, succ k l → val F' k p → val F' l r → val word k m → IndexedChild L p m r

def finiteCodeWalkF (w L U z root n word q : Nat) : F :=
  both (mapsF word n w) <| ex <| ex <| both (succF (n+2) 1) <| both (mapsF 0 1 (U+2)) <|
    both (valF 0 (z+2) (root+2)) <| both (valF 0 (n+2) (q+2)) <|
    .all <| .all <| .all <| .all <| .all <| .imp (succF 4 3) <| .imp (valF 5 4 2) <|
      .imp (valF 5 3 1) <| .imp (valF (word+7) 4 0) (indexedChildF (L+7) 2 0 1)

theorem finiteCodeWalkS (s : Nat → V) (w L U z root n word q : Nat) :
    sat (finiteCodeWalkF w L U z root n word q) s ↔ FiniteCodeWalk
      (s w) (s L) (s U) (s z) (s root) (s n) (s word) (s q) := by
  simp only [finiteCodeWalkF,FiniteCodeWalk,andS,mapsS,exS,succS,valS,sat,indexedChildS,push]

theorem finiteCodeWalkZero (H : ZF V) {w L U z root : V} (zz : void z) (ru : root ∈ U) :
    FiniteCodeWalk w L U z root z z root := by
  have nilW : maps z z w := ⟨fun p h => (zz p h).elim,fun i h => (zz i h).elim⟩
  have nilU : maps z z U := ⟨fun p h => (zz p h).elim,fun i h => (zz i h).elim⟩
  obtain ⟨t,st⟩ := adjunction H z z
  obtain ⟨F',q⟩ := appendExists H z z root
  have zr : val F' z root := (appendRead H q).mpr (.inr ⟨rfl,rfl⟩)
  exact ⟨nilW,t,F',st,appendMaps H nilU st ru q,zr,zr,fun k _ _ _ m _ _ _ km =>
    (zz k (typed nilW km).1).elim⟩

theorem finiteCodeWalkAppend (H : ZF V) {w L U z root n t word q r k : V}
    (hw : omega w) (nw : n ∈ w) (st : succ n t) (kw : k ∈ w) (ru : r ∈ U)
    (old : FiniteCodeWalk w L U z root n word q) (qr : IndexedChild L q k r) :
    ∃ word', appendAt word n k word' ∧ FiniteCodeWalk w L U z root t word' r := by
  obtain ⟨gw,t',F',so,gf,zr,nq,hf⟩ := old
  have eq := succEq H so st
  subst t'
  obtain ⟨s,ss⟩ := adjunction H t t
  obtain ⟨word',aw⟩ := appendExists H word n k
  obtain ⟨F'',af⟩ := appendExists H F' t r
  have gr := appendMaps H gf ss ru af
  have w' := appendMaps H gw st kw aw
  have z' := (appendRead H af).mpr (.inl zr)
  have tr := (appendRead H af).mpr (.inr ⟨rfl,rfl⟩)
  refine ⟨word',aw,w',s,F'',ss,gr,z',tr,?_⟩
  intro j l p u m sl jp lu jm
  have lt := (ss l).mp (typed gr lu).1
  rcases lt with lt|lt
  · have tw := (succEq H ((hw.1.2 n nw).choose_spec.2) st) ▸ (hw.1.2 n nw).choose_spec.1
    have jt : j ∈ t := (ordMember (omegaOrd H hw) tw).1 l lt j ((sl j).mpr (.inr rfl))
    have jn : j ∈ n := by
      rcases (st j).mp jt with jn|jn
      · exact jn
      · subst j
        exact (noSelfMem H t ((succEq H sl st) ▸ lt)).elim
    have p' : val F' j p := ((appendRead H af).mp jp).elim id (fun e =>
      (noSelfMem H t (e.1 ▸ jt)).elim)
    have u' : val F' l u := ((appendRead H af).mp lu).elim id (fun e =>
      (noSelfMem H t (e.1 ▸ lt)).elim)
    have m' : val word j m := ((appendRead H aw).mp jm).elim id (fun e =>
      (noSelfMem H n (e.1 ▸ jn)).elim)
    exact hf j l p u m sl p' u' m'
  · subst l
    have jn := succUniq H sl st
    subst j
    have m' : m = k := ((appendRead H aw).mp jm).elim
      (fun e => (noSelfMem H n (typed gw e).1).elim) And.right
    have u' : u = r := unique gr lu tr
    have p' : p = q := unique gr jp ((appendRead H af).mpr (.inl nq))
    exact p'.symm ▸ m'.symm ▸ u'.symm ▸ qr

def WalkCovers (w L U z root B n : V) : Prop :=
  ∀ S q, val B n S → q ∈ S → ∃ word, FiniteCodeWalk w L U z root n word q

def walkCoversF (w L U z root B n : Nat) : F :=
  .all <| .all <| .imp (valF (B+2) (n+2) 1) <| .imp (.mem 0 1) <|
    ex (finiteCodeWalkF (w+3) (L+3) (U+3) (z+3) (root+3) (n+3) 0 1)

theorem walkCoversS (s : Nat → V) (w L U z root B n : Nat) :
    sat (walkCoversF w L U z root B n) s ↔ WalkCovers
      (s w) (s L) (s U) (s z) (s root) (s B) (s n) := by
  simp only [walkCoversF,WalkCovers,sat,valS,exS,finiteCodeWalkS,push]

theorem allDescendantsReachedByWords (H : ZF V) {w a L C E Q U z root B : V}
    (hw : omega w) (lad : ladder w a L) (tw : tower w a L C E Q)
    (omegaSlots : ∀ i, le i a → lim i → ∀ n, LadderDomain L i n ↔ n ∈ w)
    (zz : void z) (ru : root ∈ U) (domain : ∀ p, p ∈ U ↔ RankedCode C a p)
    (hB : DescendantRun w L U z root B) :
    ∀ n, n ∈ w → WalkCovers w L U z root B n := by
  refine stepInduction H hw (WalkCovers w L U z root B) (walkCoversF 1 2 3 4 5 6 0)
    (push w (push L (push U (push z (push root fun _ => B)))))
    (by intro; simp only [walkCoversS,push]) ?_ ?_
  · intro n _ vz S q ns qS
    have e := emptyEq H vz zz
    subst n
    obtain ⟨T,zt,ht⟩ := hB.2.1
    have e := unique hB.1 zt ns
    subst T
    have e := ((ht q).mp qS).elim id id
    subst q
    exact ⟨z,finiteCodeWalkZero H zz ru⟩
  · intro n t nw _ s ih S r ts rS
    obtain ⟨T,nt⟩ := total hB.1 nw
    obtain ⟨ru',p,pT,i,x,j,y,k,px,ry,cc⟩ := ((hB.2.2 n t T S s nt ts) r).mp rS
    obtain ⟨word,h⟩ := ih T p nt pT
    have qr : IndexedChild L p k r := ⟨i,x,j,y,px,ry,cc⟩
    have kw := indexedChildSlot H lad tw omegaSlots ((domain p).mp ((typed hB.1 nt).2 p pT)) qr
    obtain ⟨word',_,hr⟩ := finiteCodeWalkAppend H hw nw s kw ru' h qr
    exact ⟨word',hr⟩

end IU4102.Native
