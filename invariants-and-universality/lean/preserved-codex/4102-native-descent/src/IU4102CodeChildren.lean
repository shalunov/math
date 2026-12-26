import IU4102ActualUpperUniverse
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- One actual downward read in an original tower code: the index is
unordered at successor values and a fixed coordinate at limit values. -/
def CodeChild (L i x k j y : V) : Prop :=
  (succ j i ∧ val x k y) ∨ (lim i ∧ rel L i k j ∧ val x k y)

def codeChildF (L i x k j y : Nat) : F :=
  alt (both (succF j i) (valF x k y))
    (both (limF i) (both (relF L i k j) (valF x k y)))

theorem codeChildS (s : Nat → V) (L i x k j y : Nat) :
    sat (codeChildF L i x k j y) s ↔ CodeChild (s L) (s i) (s x) (s k) (s j) (s y) := by
  simp only [codeChildF,CodeChild,orS,andS,succS,valS,limS,relS]

theorem codeChildTyped (H : ZF V) {w a L C E Q i x k j y : V}
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : le i a) (cx : row C i x) (h : CodeChild L i x k j y) :
    j ∈ i ∧ row C j y := by
  rcases h with ⟨s,xy⟩|⟨l,kj,xy⟩
  · exact ⟨(s j).mpr (.inr rfl),(typed ((successorDiagramRow H tw ia s x).mp cx) xy).2⟩
  · exact ⟨ladderRankBelow lad kj,((limitDiagramRow tw ia l x).mp cx).2 k j y kj xy⟩

theorem codeChildAtSlot (H : ZF V) {w a L C E Q i x k j y j' y' : V}
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : le i a) (cx : row C i x)
    (h : CodeChild L i x k j y) (h' : CodeChild L i x k j' y') : j = j' ∧ y = y' := by
  rcases h with ⟨s,xy⟩|⟨l,kj,xy⟩ <;> rcases h' with ⟨s',xy'⟩|⟨l',kj',xy'⟩
  · exact ⟨succUniq H s s',unique ((successorDiagramRow H tw ia s x).mp cx) xy xy'⟩
  · exact (l'.2 ⟨j,s⟩).elim
  · exact (l.2 ⟨j',s'⟩).elim
  · exact ⟨ladderRankUnique lad kj kj',unique ((limitDiagramRow tw ia l x).mp cx).1 xy xy'⟩

theorem codeChildTransport (H : ZF V) {w a L C E Q i x x' k j y : V}
    (tw : tower w a L C E Q) (ia : le i a) (h : rel E i x x')
    (c : CodeChild L i x k j y) :
    ∃ k' y', CodeChild L i x' k' j y' ∧ rel E j y y' := by
  obtain ⟨_,cx,h'⟩ := (relSame H tw ia).mp h
  rcases c with ⟨s,xy⟩|⟨li,kj,xy⟩
  · rcases h' with ⟨z,_⟩|⟨r,s',l,_⟩|⟨li,_⟩
    · exact (z j ((s j).mpr (.inr rfl))).elim
    · have e := succUniq H s' s
      subst r
      obtain ⟨k',y',ky',yy'⟩ := l k y xy
      exact ⟨k',y',.inl ⟨s,ky'⟩,yy'⟩
    · exact (li.2 ⟨j,s⟩).elim
  · rcases h' with ⟨z,_⟩|⟨r,s',_,_⟩|⟨_,q⟩
    · exact (li.1 z).elim
    · exact (li.2 ⟨r,s'⟩).elim
    · obtain ⟨y',xy'⟩ := total ((limitDiagramRow tw ia li x').mp cx).1
        (show LadderDomain L i k from ⟨j,kj⟩)
      exact ⟨k,y',.inr ⟨li,kj,xy'⟩,q k j y y' kj xy xy'⟩

/-- Unlike successor slots, an actual limit coordinate survives transport
with its literal natural index unchanged. -/
theorem codeLimitChildTransport (H : ZF V) {w a L C E Q i x x' k j y : V}
    (tw : tower w a L C E Q) (ia : le i a) (li : lim i) (h : rel E i x x')
    (kj : rel L i k j) (xy : val x k y) :
    ∃ y', val x' k y' ∧ rel E j y y' := by
  obtain ⟨_,cx,q⟩ := (relSame H tw ia).mp h
  rcases q with ⟨e,_⟩|⟨r,s,_,_⟩|⟨_,l⟩
  · exact (li.1 e).elim
  · exact (li.2 ⟨r,s⟩).elim
  · obtain ⟨y',xy'⟩ := total ((limitDiagramRow tw ia li x').mp cx).1
      (show LadderDomain L i k from ⟨j,kj⟩)
    exact ⟨y',xy',l k j y y' kj xy xy'⟩

def RankedCode (C a p : V) : Prop :=
  ∃ i x, le i a ∧ row C i x ∧ pair p i x

def rankedCodeF (C a p : Nat) : F :=
  ex <| ex <| both (alt (.mem 1 (a+2)) (.eq 1 (a+2))) <|
    both (rowF (C+2) 1 0) (pairF (p+2) 1 0)

theorem rankedCodeS (s : Nat → V) (C a p : Nat) :
    sat (rankedCodeF C a p) s ↔ RankedCode (s C) (s a) (s p) := by
  simp only [rankedCodeF,RankedCode,exS,andS,orS,sat,rowS,pairS,push,le]

theorem rankedCodeSet (H : ZF V) (C a : V) : internal (RankedCode C a) := by
  obtain ⟨B,b⟩ := adjunction H a a
  obtain ⟨R,r⟩ := rangeSetExists H C
  obtain ⟨X,x⟩ := H.2.2.2.2.1 R
  obtain ⟨P,hP⟩ := pairBound H B X
  obtain ⟨U,eU⟩ := sep H P (RankedCode C a) (rankedCodeF 1 2 0)
    (push C fun _ => a) (by intro; simp only [rankedCodeS,push])
  refine ⟨U,fun p => (eU p).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨i,y,ia,⟨T,it,h⟩,ip⟩
  exact hP i y p ((b i).mpr ia) ((x y).mpr ⟨T,(((r R).mpr rfl) T).mpr ⟨i,it⟩,h⟩) ip

end IU4102.Native
