import IU4102UnfoldedAlphabet
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def AlphabetBlock (w C X I A r f : V) : Prop :=
  ∃ d, val A r d ∧ RankedRoster w C r f ∧ AlphabetRoster w X I r d f

def alphabetBlockF (w C X I A r f : Nat) : F :=
  ex (both (valF (A+1) (r+1) 0) (both (rankedRosterF (w+1) (C+1) (r+1) (f+1))
    (alphabetRosterF (w+1) (X+1) (I+1) (r+1) 0 (f+1))))

theorem alphabetBlockS (s : Nat → V) (w C X I A r f : Nat) :
    sat (alphabetBlockF w C X I A r f) s ↔ AlphabetBlock (s w) (s C) (s X) (s I) (s A) (s r) (s f) := by
  simp only [alphabetBlockF,AlphabetBlock,exS,andS,valS,rankedRosterS,alphabetRosterS,push]

/-- One literal Replacement graph enumerates all ordinary alphabet
rows. The physical index of a descendant is inherited from the
same finite walk bank at every rank. -/
theorem actualAlphabetBank (H : ZF V) {w a C X I A : V} (hw : omega w)
    (dflt : fam A (fun r => le r a)) (typedA : ∀ r d, val A r d → row C r d)
    (rank : ∀ p r x, p ∈ X → pair p r x → row C r x)
    (inj : ∀ p q k, val I p k → val I q k → p = q) :
    ∃ U, fam U (el a) ∧ ∀ r f, val U r f ↔ r ∈ a ∧ AlphabetBlock w C X I A r f := by
  refine makeGraph H ⟨a,fun _ => Iff.rfl⟩ (AlphabetBlock w C X I A)
    (ex (both (pairF 1 2 0) (alphabetBlockF 3 4 5 6 7 2 0)))
    (push w (push C (push X (push I fun _ => A))))
    (by intros; simp only [exS,andS,pairS,alphabetBlockS,push])
    (fun _ _ _ _ => trivial) ?_
  intro r ra
  obtain ⟨d,rd⟩ := total dflt (show le r a from .inl ra)
  obtain ⟨f,hf,ef⟩ := actualAlphabetRoster H hw (typedA r d rd) (fun p x pX px => rank p r x pX px) inj
  refine ⟨f,fun g => ⟨?_,fun e => e.symm ▸ ⟨d,rd,hf,ef⟩⟩⟩
  rintro ⟨d',rd',hg,eg⟩
  have e := unique dflt rd' rd
  subst d'
  exact graphValUnique H hg hf fun k x => (eg k x).trans (ef k x).symm

theorem alphabetSlotMatches (H : ZF V) {w a L C E Q X X' I I' A r f g : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ra : le r a) (dflt : fam A (fun r => le r a))
    (gi : graph I (el X) (el w)) (gi' : graph I' (el X') (el w))
    (F' : AlphabetBlock w C X I A r f) (G' : AlphabetBlock w C X' I' A r g)
    (sim : LayerSimulation E X X') :
    CodeInclusion E r f g := by
  obtain ⟨d,rd,hf,ef⟩ := F'
  obtain ⟨d',rd',hg,eg⟩ := G'
  have e := unique dflt rd' rd
  subst d'
  intro n x nx
  rcases (seenAlphabetSlots hw gi ef).mp ⟨n,nx⟩ with n'|⟨p,pX,px⟩
  · subst x
    obtain ⟨k,kd⟩ := (seenAlphabetSlots hw gi' eg).mpr (.inl rfl)
    exact ⟨k,d,kd,(towerEquiv H tw lad ha ra).1 d (typed hf nx).2⟩
  · obtain ⟨q,qX,j,s,y,ps,qy,sy⟩ := sim p pX
    obtain ⟨e,e'⟩ := pairInj ps px
    subst j; subst s
    obtain ⟨k,ky⟩ := (seenAlphabetSlots hw gi' eg).mpr (.inr ⟨q,qX,qy⟩)
    exact ⟨k,y,ky,sy⟩

def MarkedAlphabetSlot (L A I a z f r n k x : V) : Prop :=
  val A k x ∧ ∃ j, succ j k ∧ ∃ p, pair p r x ∧ val I p j ∧ RootCodeSource L a z f n r x

def markedAlphabetSlotF (L A I a z f r n k x : Nat) : F :=
  both (valF A k x) <| ex <| both (succF 0 (k+1)) <| ex <|
    both (pairF 0 (r+2) (x+2)) <| both (valF (I+2) 0 1) <|
      rootCodeSourceF (L+2) (a+2) (z+2) (f+2) (n+2) (r+2) (x+2)

theorem markedAlphabetSlotS (s : Nat → V) (L A I a z f r n k x : Nat) :
    sat (markedAlphabetSlotF L A I a z f r n k x) s ↔
      MarkedAlphabetSlot (s L) (s A) (s I) (s a) (s z) (s f) (s r) (s n) (s k) (s x) := by
  simp only [markedAlphabetSlotF,MarkedAlphabetSlot,andS,exS,succS,valS,pairS,rootCodeSourceS,push]

/-- The mark is a second channel, not an ordinary descendant tag.
A member may occur both ordinarily and as a root; every root's
original coordinate and class are recovered despite repetitions. -/
theorem exactAlphabetMarks (H : ZF V)
    {w a L C E Q U z f p D X I r d A n Z : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (domain : ∀ p, p ∈ U ↔ RankedCode C a p) (cf : row C a f) (pf : pair p a f)
    (hD : DescendantRun w L U z p D) (desc : ∀ q, q ∈ X ↔ IsDescendant D q)
    (gi : graph I (el X) (el w)) (hA : AlphabetRoster w X I r d A) :
    RootSignal L C E a z f n r Z ↔
      ∃ k x, MarkedAlphabetSlot L A I a z f r n k x ∧ RankRead C E r x Z := by
  refine rootCodeSourceLabel.trans ⟨?_,?_⟩
  · rintro ⟨x,rx,rxZ⟩
    obtain ⟨q,qx⟩ := pairExists H r x
    have qX := (desc q).mpr (rootCodeSourceDescendant H hw ha lad tw domain cf pf hD qx rx).2.2
    obtain ⟨k,ik⟩ := total gi qX
    obtain ⟨j,jw,sj⟩ := hw.1.2 k (typed gi ik).2
    exact ⟨j,x,⟨(hA j x).mpr ⟨jw,.inr ⟨k,sj,.inl ⟨q,qX,qx,ik⟩⟩⟩,k,sj,q,qx,ik,rx⟩,rxZ⟩
  · rintro ⟨k,x,⟨_,j,_,p',_,_,rx⟩,rxZ⟩
    exact ⟨x,rx,rxZ⟩

end IU4102.Native
