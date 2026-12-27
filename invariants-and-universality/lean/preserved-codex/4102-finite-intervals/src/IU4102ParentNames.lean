import IU4102OneStepAttainment
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Names in the two channels refer to the same dictionary. Unlike the
mask, the parent channel is empty precisely at a root. -/
def ParentName (N p J k m : V) : Prop :=
  ∃ i x r, HistoryParent p J k i x ∧ pair r i x ∧ val N r m

def parentNameF (N p J k m : Nat) : F :=
  ex <| ex <| ex <| both (ex <| ex <| both (parentCoordF (p+5) (k+5) 4 1)
    (both (valF (J+5) 4 0) (valF 0 1 3))) (both (pairF 0 2 1) (valF (N+3) 0 (m+3)))

theorem parentNameS (s : Nat → V) (N p J k m : Nat) :
    sat (parentNameF N p J k m) s ↔ ParentName (s N) (s p) (s J) (s k) (s m) := by
  simp only [parentNameF,ParentName,HistoryParent,exS,andS,parentCoordS,valS,pairS,push]

def CoversRows (N i J : V) : Prop :=
  ∀ r t k x, r ∈ i → val J r t → val t k x → ∃ p m, pair p r x ∧ val N p m

def ExactNames (N E : V) : Prop :=
  ∀ i x y p q n m, pair p i x → pair q i y → val N p n → val N q m → (n = m ↔ rel E i x y)

theorem parentNameKernel (H : ZF V) {w C E i j p N R S k l : V} {Dom : V → Prop}
    (sj : succ j i) (pl : ParentPlan w j p)
    (one : ∀ r s n m, ParentCoord p k r n → ParentCoord p l s m → r = s)
    (pr : ReadPast w C i R) (ps : ReadPast w C i S)
    (gN : graph N Dom (el w)) (names : ExactNames N E)
    (cr : CoversRows N i R) (cs : CoversRows N i S) :
    ParentKernel E p R S k l ↔ ∀ m, m ∈ w → (ParentName N p R k m ↔ ParentName N p S l m) := by
  have find {T t r x : V} (c : CoversRows N i T) (v : HistoryParent p T t r x) :
      ∃ q m, pair q r x ∧ val N q m := by
    obtain ⟨n,f,pn,rf,nx⟩ := v
    exact c r f n x ((sj r).mpr (pl.typed t r n pn).2.1) rf nx
  have hitP {T t : V} (c : CoversRows N i T) (pt : ReadPast w C i T)
      (ex : ∃ r n, ParentCoord p t r n) : ∃ m, m ∈ w ∧ ParentName N p T t m := by
    obtain ⟨r,n,pn⟩ := ex
    obtain ⟨_,rj,nw⟩ := pl.typed t r n pn
    obtain ⟨f,rf⟩ := total pt.family ((sj r).mpr rj)
    obtain ⟨x,nx⟩ := total (pt.typedRows r f rf) nw
    have h : HistoryParent p T t r x := ⟨n,f,pn,rf,nx⟩
    obtain ⟨q,m,qp,qm⟩ := find c h
    exact ⟨m,(typed gN qm).2,r,x,q,h,qp,qm⟩
  have single {T t r x q n : V} (pt : ReadPast w C i T)
      (h : HistoryParent p T t r x) (qx : pair q r x) (qn : val N q n) (m : V) :
      ParentName N p T t m ↔ m = n := by
    refine ⟨?_,fun e => ⟨r,x,q,h,qx,e.symm ▸ qn⟩⟩
    rintro ⟨r',x',q',h',qx',qm⟩
    obtain ⟨e,e'⟩ := historyParentUnique pl pt.family pt.typedRows h' h
    subst r'; subst x'
    exact unique gN ((pairEq H qx' qx) ▸ qm) qn
  constructor
  · rintro (⟨no,no'⟩|⟨r,x,y,px,py,xy⟩) m _
    · exact ⟨fun ⟨r,_,_,⟨n,_,pn,_⟩,_⟩ => (no ⟨r,n,pn⟩).elim,
        fun ⟨r,_,_,⟨n,_,pn,_⟩,_⟩ => (no' ⟨r,n,pn⟩).elim⟩
    · obtain ⟨u,n,ux,un⟩ := find cr px
      obtain ⟨v,o,vy,vo⟩ := find cs py
      have e := (names r x y u v n o ux vy un vo).mpr xy
      subst o
      exact (single pr px ux un m).trans (single ps py vy vo m).symm
  · intro h
    by_cases hk : ∃ r n, ParentCoord p k r n
    · obtain ⟨m,mw,r,x,u,px,ux,um⟩ := hitP cr pr hk
      obtain ⟨s,y,v,py,vy,vm⟩ := (h m mw).mp ⟨r,x,u,px,ux,um⟩
      have e : r = s := by
        obtain ⟨n,_,pn,_⟩ := px
        obtain ⟨n',_,pn',_⟩ := py
        exact one r s n n' pn pn'
      subst s
      exact .inr ⟨r,x,y,px,py,(names r x y u v m m ux vy um vm).mp rfl⟩
    · refine .inl ⟨hk,?_⟩
      intro hl
      obtain ⟨m,mw,ml⟩ := hitP cs ps hl
      obtain ⟨r,_,_,⟨n,_,pn,_⟩,_⟩ := (h m mw).mpr ml
      exact hk ⟨r,n,pn⟩

def EdgeProbe (N P D J i k n m : V) : Prop :=
  (void n ∧ ∃ j U M f, succ j i ∧ val D i M ∧ val M k U ∧ val J j f ∧ SelectedName N j U f m) ∨
  (¬ void n ∧ ∃ p, val P i p ∧ ParentName N p J k m)

def edgeProbeF (N P D J i k n m : Nat) : F :=
  alt (both (voidF n) <| ex <| ex <| ex <| ex <| both (succF 3 (i+4)) <|
    both (valF (D+4) (i+4) 1) <| both (valF 1 (k+4) 2) <|
    both (valF (J+4) 3 0) (selectedNameF (N+4) 3 2 0 (m+4)))
    (both (.imp (voidF n) .bot) (ex (both (valF (P+1) (i+1) 0)
      (parentNameF (N+1) 0 (J+1) (k+1) (m+1)))))

theorem edgeProbeS (s : Nat → V) (N P D J i k n m : Nat) :
    sat (edgeProbeF N P D J i k n m) s ↔
      EdgeProbe (s N) (s P) (s D) (s J) (s i) (s k) (s n) (s m) := by
  simp only [edgeProbeF,EdgeProbe,orS,andS,voidS,exS,succS,valS,selectedNameS,sat,parentNameS,push,Not]

end IU4102.Native
