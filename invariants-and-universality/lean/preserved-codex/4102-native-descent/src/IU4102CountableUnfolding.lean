import IU4102FiniteCodeWalk
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def WalkStageEqual (F G n : V) : Prop := ∀ x y, val F n x → val G n y → x = y

def walkStageEqualF (P G n : Nat) : F :=
  .all <| .all <| .imp (valF (P+2) (n+2) 1) <| .imp (valF (G+2) (n+2) 0) (.eq 1 0)

theorem walkStageEqualS (s : Nat → V) (F G n : Nat) :
    sat (walkStageEqualF F G n) s ↔ WalkStageEqual (s F) (s G) (s n) := by
  simp only [walkStageEqualF,WalkStageEqual,sat,valS,push]

theorem finiteCodeWalkEndpoint (H : ZF V) {w a L C E Q U z root n m word p q : V}
    (hw : omega w) (lad : ladder w a L) (tw : tower w a L C E Q) (zz : void z) (nw : n ∈ w)
    (domain : ∀ p, p ∈ U ↔ RankedCode C a p)
    (left : FiniteCodeWalk w L U z root n word p) (right : FiniteCodeWalk w L U z root m word q) :
    p = q := by
  obtain ⟨wl,t,F,nt,gf,zf,np,lf⟩ := left
  obtain ⟨wr,s,G,ms,gg,zg,mq,lg⟩ := right
  have e := domEq H wr wl
  subst m
  have e := succEq H ms nt
  subst s
  obtain ⟨t',tw',st⟩ := hw.1.2 n nw
  have tw' : t ∈ w := (succEq H st nt) ▸ tw'
  have all : ∀ j, j ∈ w → j ∈ t → WalkStageEqual F G j := by
    refine stepInduction H hw (fun j => j ∈ t → WalkStageEqual F G j)
      (.imp (.mem 0 1) (walkStageEqualF 2 3 0)) (push t (push F fun _ => G))
      (by intros; simp only [sat,walkStageEqualS,push]) ?_ ?_
    · intro j _ v _ x y jx jy
      have e := emptyEq H v zz
      subst j
      exact (unique gf jx zf).trans (unique gg zg jy)
    · intro j k _ _ sk prev kt x y kx ky
      have jt := (ordMember (omegaOrd H hw) tw').1 k kt j ((sk j).mpr (.inr rfl))
      have jn : j ∈ n := by
        rcases (nt j).mp jt with jn|jn
        · exact jn
        · subst j
          exact (noSelfMem H t ((succEq H sk nt) ▸ kt)).elim
      obtain ⟨u,ju⟩ := total gf jt
      obtain ⟨v,jv⟩ := total gg jt
      obtain ⟨r,jr⟩ := total wl jn
      have uv := prev jt u v ju jv
      subst v
      exact indexedChildUnique H lad tw ((domain u).mp (typed gf ju).2)
        (lf j k u x r sk ju kx jr) (lg j k u y r sk jv ky jr)
  exact all n nw ((nt n).mpr (.inr rfl)) p q np mq

def WordReadsCode (w L U z root word q : V) : Prop :=
  ∃ n, n ∈ w ∧ FiniteCodeWalk w L U z root n word q

def wordReadsCodeF (w L U z root word q : Nat) : F :=
  ex (both (.mem 0 (w+1)) (finiteCodeWalkF (w+1) (L+1) (U+1) (z+1)
    (root+1) 0 (word+1) (q+1)))

theorem wordReadsCodeS (s : Nat → V) (w L U z root word q : Nat) :
    sat (wordReadsCodeF w L U z root word q) s ↔ WordReadsCode (s w) (s L) (s U) (s z)
      (s root) (s word) (s q) := by
  simp only [wordReadsCodeF,WordReadsCode,exS,andS,sat,finiteCodeWalkS,push]

def CandidateWordIndex (w L U z root I q n : V) : Prop :=
  ∃ h, val I h n ∧ WordReadsCode w L U z root h q

def candidateWordIndexF (w L U z root I q n : Nat) : F :=
  ex (both (valF (I+1) 0 (n+1)) (wordReadsCodeF (w+1) (L+1) (U+1) (z+1) (root+1) 0 (q+1)))

theorem candidateWordIndexS (s : Nat → V) (w L U z root I q n : Nat) :
    sat (candidateWordIndexF w L U z root I q n) s ↔ CandidateWordIndex
      (s w) (s L) (s U) (s z) (s root) (s I) (s q) (s n) := by
  simp only [candidateWordIndexF,CandidateWordIndex,exS,andS,valS,wordReadsCodeS,push]

/-- A real internal injection of the entire descendant carrier into ω.
The first natural index of a witnessing finite walk is used, not
countable choice across ranks or individual descendant labels. -/
theorem countableDescendantSet (H : ZF V) {w a L C E Q U z root B X : V}
    (hw : omega w) (ad : AD w) (lad : ladder w a L) (tw : tower w a L C E Q)
    (omegaSlots : ∀ i, le i a → lim i → ∀ n, LadderDomain L i n ↔ n ∈ w)
    (zz : void z) (ru : root ∈ U) (domain : ∀ p, p ∈ U ↔ RankedCode C a p)
    (hB : DescendantRun w L U z root B) (hX : ∀ q, q ∈ X ↔ IsDescendant B q) :
    emb (el X) (el w) := by
  obtain ⟨I,hI,ii⟩ := historyIndex H hw ad
  refine injectIndex H (omegaOrd H hw) (CandidateWordIndex w L U z root I)
    (candidateWordIndexF 2 3 4 5 6 7 1 0)
    (push w (push L (push U (push z (push root fun _ => I)))))
    (by intros; simp only [candidateWordIndexS,push]) ?_ ?_
  · intro q qX
    obtain ⟨m,S,ms,qs⟩ := (hX q).mp qX
    have mw := (typed hB.1 ms).1
    obtain ⟨h,f⟩ := allDescendantsReachedByWords H hw lad tw omegaSlots zz ru domain hB m mw S q ms qs
    obtain ⟨n,hn⟩ := total hI ⟨m,mw,f.1⟩
    exact ⟨n,(typed hI hn).2,h,hn,m,mw,f⟩
  · rintro x y n _ _ _ ⟨h,hn,k,kw,left⟩ ⟨h',hn',m,mw,right⟩
    have e := ii h' h n hn' hn
    subst h'
    exact finiteCodeWalkEndpoint H hw lad tw zz kw domain left right

/-- Core of the printed unfolding step: each actual input code has an
actual single countable carrier of all finite descendants. Equivalent
input codes yield the same rankwise descendant values in both directions.
Root marking and placement into physical addressed rosters are separate. -/
theorem actualCountableUnfolding (H : ZF V) {w a L C E Q i x y : V}
    (hw : omega w) (ad : AD w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (omegaSlots : ∀ i, le i a → lim i → ∀ n, LadderDomain L i n ↔ n ∈ w)
    (ia : le i a) (xy : rel E i x y) :
    ∃ U z p q D G X Y,
      (∀ r, r ∈ U ↔ RankedCode C a r) ∧ pair p i x ∧ pair q i y ∧
      DescendantRun w L U z p D ∧ DescendantRun w L U z q G ∧
      (∀ r, r ∈ X ↔ IsDescendant D r) ∧ (∀ r, r ∈ Y ↔ IsDescendant G r) ∧
      emb (el X) (el w) ∧ emb (el Y) (el w) ∧
      LayerSimulation E X Y ∧ LayerSimulation E Y X := by
  obtain ⟨U,hU⟩ := rankedCodeSet H C a
  obtain ⟨z,zw,zz⟩ := hw.1.1
  obtain ⟨p,hp⟩ := pairExists H i x
  obtain ⟨q,hq⟩ := pairExists H i y
  obtain ⟨cx,cy,_⟩ := (relSame H tw ia).mp xy
  have pu := (hU p).mpr ⟨i,x,ia,cx,hp⟩
  have qu := (hU q).mpr ⟨i,y,ia,cy,hq⟩
  obtain ⟨D,hD⟩ := actualDescendantRun (L := L) H hw zw zz pu
  obtain ⟨G,hG⟩ := actualDescendantRun (L := L) H hw zw zz qu
  obtain ⟨X,x'⟩ := descendantSet H hD
  obtain ⟨Y,y'⟩ := descendantSet H hG
  exact ⟨U,z,p,q,D,G,X,Y,hU,hp,hq,hD,hG,x',y',
    countableDescendantSet H hw ad lad tw omegaSlots zz pu hU hD x',
    countableDescendantSet H hw ad lad tw omegaSlots zz qu hU hG y',
    allDescendantsEquivalent H hw ha lad tw zz hU hD hG x' y' pu ⟨i,x,y,hp,hq,xy⟩⟩

end IU4102.Native
