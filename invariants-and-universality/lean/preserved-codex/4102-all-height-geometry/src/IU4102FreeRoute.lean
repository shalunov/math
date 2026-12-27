import IU4102FreeOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def FreeRoute (w L u i K : V) : Prop :=
  ∃ l z, val L i l ∧ firstOn w (fun n => ∃ r, val l n r ∧ u ∈ r) z ∧
    CanonicalRungRoute w L i l w z K

def freeRouteF (w L u i K : Nat) : F :=
  ex <| ex <| both (valF (L+2) (i+2) 1) <|
    both (both (.mem 0 (w+2)) (both (ex (both (valF 2 1 0) (.mem (u+3) 0)))
      (.all (.imp (.mem 0 1) (.imp (ex (both (valF 3 1 0) (.mem (u+4) 0))) .bot)))))
      (canonicalRungRouteF (w+2) (L+2) (i+2) 1 (w+2) 0 (K+2))

theorem freeRouteS (s : Nat → V) (w L u i K : Nat) :
    sat (freeRouteF w L u i K) s ↔
      FreeRoute (s w) (s L) (s u) (s i) (s K) := by
  simp only [freeRouteF,FreeRoute,firstOn,exS,andS,valS,sat,Not,canonicalRungRouteS,push]

theorem FreeRoute.uniqueRoute (H : ZF V) {w a L u i K K' : V}
    (hw : omega w) (lad : ladder w a L)
    (p : FreeRoute w L u i K) (q : FreeRoute w L u i K') : K = K' := by
  obtain ⟨l,z,il,hz,hk⟩ := p
  obtain ⟨r,t,ir,ht,hk'⟩ := q
  have el' := unique lad.1 ir il
  subst r
  have et := firstUnique H (omegaOrd H hw) ht hz
  subst t
  exact canonicalRungRouteUnique H hw (omegaOrd H hw) hk hk'

theorem FreeRoute.graphAt {w L u i K : V} (p : FreeRoute w L u i K) : maps K w w := by
  obtain ⟨_,_,_,_,r⟩ := p
  exact r.1

theorem FreeRoute.distinct (H : ZF V) {w L u i K : V}
    (hw : omega w) (p : FreeRoute w L u i K) : inj K := by
  obtain ⟨_,_,_,_,r⟩ := p
  exact canonicalRungRouteInj H hw r

theorem FreeRoute.after {w a L u i K n m r : V}
    (lad : ladder w a L) (oi : ord i) (p : FreeRoute w L u i K)
    (nm : val K n m) (mr : rel L i m r) : u ∈ r := by
  obtain ⟨l,z,il,⟨_,⟨t,zt,ut⟩,_⟩,rte⟩ := p
  obtain ⟨_,_,m'⟩ := rte.2 n m nm
  have tr' := ladderStrict lad mr (show rel L i z t from ⟨l,il,zt⟩) m'.2.1.1
  exact (ordMember oi (ladderRankBelow lad mr)).1 t tr' u ut

theorem FreeRoute.increasing {w L u i K n m r s : V}
    (p : FreeRoute w L u i K) (nr : val K n r) (ms : val K m s) (nm : n ∈ m) : r ∈ s := by
  obtain ⟨_,_,_,_,rte⟩ := p
  obtain ⟨T,pt,h⟩ := rte.2 m s ms
  exact h.2.1.2.2 n r ((valPast pt).mpr ⟨nm,nr⟩)

theorem ladderRun (H : ZF V) {w a L i l : V} (hw : omega w) (ha : ord a)
    (lad : ladder w a L) (ia : le i a) (li : lim i)
    (rungs : ∀ n r, rel L i n r → ∃ j, succ j r) (il : val L i l) :
    maps l w i ∧ ∀ t, t ∈ i → ∃ n r, val l n r ∧ t ∈ r := by
  rcases lad.2 i l il with wrong|right
  · obtain ⟨z,_,zz⟩ := hw.1.1
    have zi := emptyBelow H zz (leOrd ha ia) li.1
    obtain ⟨b,s⟩ := rungs z z ⟨l,il,wrong.2 z zi⟩
    exact (zz b (succMem s)).elim
  · exact ⟨right.1,right.2.2⟩

theorem actualFreeRoute (H : ZF V) {w a L C E Q u i : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : i ∈ a) (ui : u ∈ i) (li : lim i)
    (rungs : ∀ n r, rel L i n r → ∃ j, succ j r)
    (dom : ∀ n, LadderDomain L i n ↔ n ∈ w) :
    ∃ K, ∀ K', FreeRoute w L u i K' ↔ K' = K := by
  obtain ⟨l,il⟩ := total lad.1 (x := i) ⟨.inl ia,li⟩
  obtain ⟨gl,cof⟩ := ladderRun H hw ha lad (.inl ia) li rungs il
  obtain ⟨n,r,nr,ur⟩ := cof u ui
  obtain ⟨z,hz⟩ := firstExists H (omegaOrd H hw) (fun n => ∃ r, val l n r ∧ u ∈ r)
    (ex (both (valF 2 1 0) (.mem 3 0))) (push l fun _ => u)
    (by intros; simp only [exS,andS,valS,sat,push]) ⟨n,(typed gl nr).1,r,nr,ur⟩
  obtain ⟨K,rte⟩ := actualCanonicalRungRoute H hw ha (.inl ia) li lad tw (omegaOrd H hw)
    (fun n => (dom n).symm) (fun k kw => by
      obtain ⟨m,mw,s⟩ := hw.1.2 k kw
      exact ⟨m,mw,succMem s⟩) gl hz.1
  have p : FreeRoute w L u i K := ⟨l,z,il,hz,rte⟩
  exact ⟨K,fun K' => ⟨fun q => q.uniqueRoute H hw lad p,fun e => e.symm ▸ p⟩⟩

end IU4102.Native
