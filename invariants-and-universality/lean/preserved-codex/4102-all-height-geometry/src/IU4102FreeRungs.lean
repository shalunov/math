import IU4102FreeRoute
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def FreeRung (L i f K n c : V) : Prop :=
  ∃ m r, val K n m ∧ rel L i m r ∧ val f c r

def freeRungF (L i f K n c : Nat) : F :=
  ex <| ex <| both (valF (K+2) (n+2) 1) <| both (relF (L+2) (i+2) 1 0) (valF (f+2) (c+2) 0)

theorem freeRungS (s : Nat → V) (L i f K n c : Nat) :
    sat (freeRungF L i f K n c) s ↔
      FreeRung (s L) (s i) (s f) (s K) (s n) (s c) := by
  simp only [freeRungF,FreeRung,exS,andS,valS,relS,push]

def FreeRungs (w L u i f b t : V) : Prop :=
  ∃ K, FreeRoute w L u i K ∧ maps t w b ∧ ∀ n c, val t n c ↔ n ∈ w ∧ FreeRung L i f K n c

def freeRungsF (w L u i f b t : Nat) : F :=
  ex <| both (freeRouteF (w+1) (L+1) (u+1) (i+1) 0) <| both (mapsF (t+1) (w+1) (b+1)) <|
    .all <| .all <| iffF (valF (t+3) 1 0) (both (.mem 1 (w+3)) (freeRungF (L+3) (i+3) (f+3) 2 1 0))

theorem freeRungsS (s : Nat → V) (w L u i f b t : Nat) :
    sat (freeRungsF w L u i f b t) s ↔
      FreeRungs (s w) (s L) (s u) (s i) (s f) (s b) (s t) := by
  simp only [freeRungsF,FreeRungs,exS,andS,freeRouteS,mapsS,sat,iffS,valS,freeRungS,push]

theorem actualFreeRungs (H : ZF V) {w a L C E Q u v d f b i : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (uv : u ∈ v) (va : le v a) (od : ord d) (p : FreeOrder u v d f)
    (bi : val f b i) (lb : lim b) (rungs : ∀ n r, rel L i n r → ∃ j, succ j r)
    (dom : ∀ n, LadderDomain L i n ↔ n ∈ w) :
    ∃ t, IncreasingLadder w b t ∧ ∀ t', FreeRungs w L u i f b t' ↔ t' = t := by
  have ov := leOrd ha va
  have iv := (typed p.dom bi).2.1
  have oi := ordMember ov iv
  have ia := subOfLe ha va i iv
  have ui := p.above H ov od uv bi lb.1
  have li := p.limit H ov od uv bi lb
  obtain ⟨K,ek⟩ := actualFreeRoute H hw ha lad tw ia ui li rungs dom
  have rt := (ek K).mpr rfl
  obtain ⟨t,gt,et⟩ := codedGraph (A := el w) (T := el b) H ⟨w,fun _ => Iff.rfl⟩
    (FreeRung L i f K) (freeRungF 2 3 4 5 1 0) (push L (push i (push f fun _ => K)))
    (by intros; simp only [freeRungS,push]) (by
      intro n nw
      obtain ⟨m,nm⟩ := total rt.graphAt nw
      obtain ⟨r,mr⟩ := (dom m).mpr (typed rt.graphAt nm).2
      have ri := ladderRankBelow lad mr
      have ur := rt.after lad oi nm mr
      obtain ⟨c,cr⟩ := p.onto r (ov.1 i iv r ri)
        (fun ru => noSelfMem H r ((ordMember oi ri).1 u ur r ru))
      refine ⟨c,(p.mono c b r i cr bi).mpr ri,fun e => ⟨?_,fun eq =>
        ⟨m,r,nm,mr,eq.symm ▸ cr⟩⟩⟩
      rintro ⟨m',r',nm',mr',er⟩
      have em := unique rt.graphAt nm' nm
      subst m'
      have eq := ladderRankUnique lad mr' mr
      subst r'
      exact tailUnique H (p.index H ov od er) (p.index H ov od cr))
  refine ⟨t,⟨gt,?_,?_⟩,fun t' => ⟨?_,fun e => ⟨K,rt,e.symm ▸ gt,e.symm ▸ et⟩⟩⟩
  · intro n m x y nx my nm
    obtain ⟨_,j,r,nj,jr,xr⟩ := (et n x).mp nx
    obtain ⟨_,k,s,mk,ks,ys⟩ := (et m y).mp my
    exact (p.mono x y r s xr ys).mpr (ladderStrict lad ks jr (rt.increasing nj mk nm))
  · intro x xb
    obtain ⟨s,xs⟩ := total p.dom (od.1 b (typed p.dom bi).1 x xb)
    have si := (p.mono x b s i xs bi).mp xb
    obtain ⟨l,z,il,_,rk⟩ := rt
    obtain ⟨gl,cof⟩ := ladderRun H hw ha lad (.inl ia) li rungs il
    obtain ⟨n,r,nr,sr⟩ := cof s si
    obtain ⟨y,ny⟩ := total gt (typed gl nr).1
    obtain ⟨_,m,r',nm,mr,yr⟩ := (et n y).mp ny
    obtain ⟨r'',mr',le'⟩ := canonicalRungRouteHigh rk nm nr
    have er := ladderRankUnique lad mr' mr
    subst r''
    exact ⟨n,y,ny,(p.mono x y s r' xs yr).mpr
      (le'.elim (fun rr => (ordMember oi (ladderRankBelow lad mr)).1 r rr s sr) (fun e => e ▸ sr))⟩
  · rintro ⟨K',rt',gt',et'⟩
    have eq := (ek K').mp rt'
    subst K'
    exact graphValUnique H gt' gt fun n c => (et' n c).trans (et n c).symm

end IU4102.Native
