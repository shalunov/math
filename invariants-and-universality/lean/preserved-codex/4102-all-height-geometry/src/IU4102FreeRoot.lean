import IU4102FreeComparison
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


theorem triplePredecessor (H : ZF V) {w a z r b : V}
    (hw : omega w) (zz : void z) (tr : TripleRank w a z r) (br : succ b r) :
    ∃ c, succ c b := by
  obtain ⟨t,h,f,n,_,_,_,nw,nz,run,nr⟩ := tr
  rcases natCases H hw n nw with zn|⟨m,mw,mn⟩
  · exact (nz (emptyEq H zn zz)).elim
  obtain ⟨x,mx⟩ := total run.1 mw
  obtain ⟨p,q,_,pq,qr⟩ := run.2.2 m n x r mn mx nr
  exact ⟨p,(succUniq H qr br) ▸ pq⟩

theorem ladderSameRank (H : ZF V) {w d S n m r : V}
    (hw : omega w) (lad : ladder w d S)
    (slots : ∀ i, le i d → lim i → ∀ k, LadderDomain S i k ↔ k ∈ w)
    (ld : lim d) (nr : rel S d n r) (mr : rel S d m r) : n = m := by
  have dom := slots d (.inr rfl) ld
  rcases comparable H (omegaOrd H hw) ((dom n).mp ⟨r,nr⟩) ((dom m).mp ⟨r,mr⟩) with (p|p)|p
  · exact (noSelfMem H r (ladderStrict lad mr nr p)).elim
  · exact p
  · exact (noSelfMem H r (ladderStrict lad nr mr p)).elim

theorem RootFlag.pass (H : ZF V) {w d S C E Q z t t' b x y : V}
    (flag : RootFlag S E d z t b x) (hd : ord d) (lad : ladder w d S)
    (tw : tower w d S C E Q) (top : rel E d t t') (eq : rel E b x y) :
    RootFlag S E d z t' b y := by
  obtain ⟨ld,n,v,⟨_,s,_⟩|⟨_,r,T,nr,br,nt,k,kv⟩,xv⟩ := flag
  · exact (ld.2 ⟨b,s⟩).elim
  obtain ⟨ct,ct',_⟩ := (relSame H tw (.inr rfl)).mp top
  have nr' : LadderDomain S d n := ⟨r,nr⟩
  obtain ⟨T',nt'⟩ := total ((limitDiagramRow tw (.inr rfl) ld t').mp ct').1 nr'
  have pair' := (limitValueKernel H tw (.inr rfl) ld ct ct').mp top n r T T' nr nt nt'
  have rd := ladderRankBelow lad nr
  obtain ⟨v₀,v₁,_⟩ := (relSame H tw (.inl rd)).mp pair'
  have row' := successorDiagramRow H tw (.inl rd) br
  obtain ⟨l,u,lu,vu⟩ := ((successorRosterKernel H tw (.inl rd) br ((row' T).mp v₀)
    ((row' T').mp v₁)).mp pair').1 k v kv
  have e := towerEquiv H tw lad hd (.inl (hd.1 r rd b (succMem br)))
  exact ⟨ld,n,u,.inr ⟨ld,r,T',nr,br,nt',l,lu⟩,
    e.2.2 y x u (e.2.1 x y eq) (e.2.2 x v u xv vu)⟩

theorem RootFlag.recover (H : ZF V) {w d S C E Q z t b x n r T : V}
    (flag : RootFlag S E d z t b x) (hw : omega w) (lad : ladder w d S)
    (tw : tower w d S C E Q) (ct : row C d t)
    (slots : ∀ i, le i d → lim i → ∀ k, LadderDomain S i k ↔ k ∈ w)
    (nr : rel S d n r) (br : succ b r) (nt : val t n T) :
    ∃ k y, val T k y ∧ rel E b x y := by
  obtain ⟨ld,m,y,⟨_,s,_⟩|⟨_,r',T',mr,br',mt,k,ky⟩,xy⟩ := flag
  · exact (ld.2 ⟨b,s⟩).elim
  have er := succEq H br' br
  subst r'
  have em := ladderSameRank H hw lad slots ld mr nr
  subst m
  have et := unique ((limitDiagramRow tw (.inr rfl) ld t).mp ct).1 mt nt
  exact ⟨k,y,et ▸ ky,xy⟩


end IU4102.Native
