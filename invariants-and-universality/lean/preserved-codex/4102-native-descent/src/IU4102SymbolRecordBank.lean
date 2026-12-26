import IU4102FiniteSymbolRoster
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def actualTupleOutputF (w C J r z h A T : Nat) : F :=
  both (rankedRosterF w C r T) <| .all <| .all <|
    iffF (valF (T+2) 1 0) (both (.mem 1 (w+2)) (tupleSlotF (J+2) (r+2) (z+2) (h+2) (A+2) 1 0))

theorem actualTupleOutputS (s : Nat → V) (w C J r z h A T : Nat) :
    sat (actualTupleOutputF w C J r z h A T) s ↔
      ActualTupleOutput (s w) (s C) (s J) (s r) (s z) (s h) (s A) (s T) := by
  simp only [actualTupleOutputF,ActualTupleOutput,andS,rankedRosterS,sat,iffS,valS,tupleSlotS,push]

def rankedRecordOutputF (w C L A I J r z seed m args T n : Nat) : F :=
  ex <| ex <| both (taggedFieldF (J+2) (r+2) (m+2) (seed+2) 1) <|
    both (rowF (C+2) (r+2) 1) <| both (rankedRosterF (n+2) (C+2) (r+2) 0) <|
      both (.all (.all (iffF (valF 2 1 0)
        (both (.mem 1 (n+4)) (rankedArgumentAtF (w+4) (L+4) (A+4) (I+4) (J+4) (r+4) (args+4) 1 0)))))
        (actualTupleOutputF (w+2) (C+2) (J+2) (r+2) (z+2) 1 0 (T+2))

theorem rankedRecordOutputS (s : Nat → V) (w C L A I J r z seed m args T n : Nat) :
    sat (rankedRecordOutputF w C L A I J r z seed m args T n) s ↔
      RankedRecordOutput (s w) (s C) (s L) (s A) (s I) (s J) (s r) (s z)
        (s seed) (s m) (s args) (s T) (el (s n)) := by
  simp only [rankedRecordOutputF,RankedRecordOutput,exS,andS,taggedFieldS,rowS,rankedRosterS,
    RankedRoster,sat,iffS,valS,el,rankedArgumentAtS,actualTupleOutputS,push]

theorem rankedRecordUnique (H : ZF V)
    {w C E J L A I r z seed m args T S : V} {Dom : V → Prop}
    (mw : m ∈ w) (hs : row C r seed) (tag : NumberedTagReadout w C E r J)
    (left : RankedRecordOutput w C L A I J r z seed m args T Dom)
    (right : RankedRecordOutput w C L A I J r z seed m args S Dom) : T = S := by
  obtain ⟨h,F',th,_,gF,eF,l⟩ := left
  obtain ⟨h',G',th',_,gG,eG,r'⟩ := right
  obtain ⟨u,_,eu⟩ := tag.total m seed mw hs
  have e := ((eu h').mp th').trans ((eu h).mp th).symm
  subst h'
  have e := graphValUnique H gG gF fun k u => (eG k u).trans (eF k u).symm
  subst G'
  exact graphValUnique H l.1 r'.1 fun k u => (l.2 k u).trans (r'.2 k u).symm

def SymbolRecordAt (w X C L A I J r z seed p T : V) : Prop :=
  ∃ m args n, pair p m args ∧ m ∈ w ∧ n ∈ w ∧ maps args n X ∧
    RankedRecordOutput w C L A I J r z seed m args T (el n)

def symbolRecordAtF (w X C L A I J r z seed p T : Nat) : F :=
  ex <| ex <| ex <| both (pairF (p+3) 2 1) <| both (.mem 2 (w+3)) <|
    both (.mem 0 (w+3)) <| both (mapsF 1 0 (X+3)) <|
      rankedRecordOutputF (w+3) (C+3) (L+3) (A+3) (I+3) (J+3) (r+3) (z+3) (seed+3) 2 1 (T+3) 0

theorem symbolRecordAtS (s : Nat → V) (w X C L A I J r z seed p T : Nat) :
    sat (symbolRecordAtF w X C L A I J r z seed p T) s ↔ SymbolRecordAt
      (s w) (s X) (s C) (s L) (s A) (s I) (s J) (s r) (s z) (s seed) (s p) (s T) := by
  simp only [symbolRecordAtF,SymbolRecordAt,exS,andS,pairS,sat,mapsS,rankedRecordOutputS,push]

/-- All integer/finite-tuple symbols over the same actual earlier
alphabet have their record codes simultaneously in one model
graph, not an external family of individually chosen witnesses. -/
theorem actualSymbolRecordBank (H : ZF V)
    {w a L C E Q A I J i r z seed X : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : le i a) (si : succ r i) (hA : fam A (fun r => le r a))
    (typeA : ∀ r x, val A r x → row C r x) (hI : graph I (fun r => le r a) (el w))
    (tag : NumberedTagReadout w C E r J) (zw : z ∈ w) (cs : row C r seed)
    (rankX : ∀ p, p ∈ X → RankedCode C r p) :
    ∃ G, graph G (FiniteSymbol w X) (row C i) ∧
       ∀ p T, val G p T ↔ FiniteSymbol w X p ∧ SymbolRecordAt w X C L A I J r z seed p T := by
  refine makeGraph H (finiteSymbolCarrier H hw) (SymbolRecordAt w X C L A I J r z seed)
    (ex (both (pairF 1 2 0) (symbolRecordAtF 3 4 5 6 7 8 9 10 11 12 2 0)))
    (push w (push X (push C (push L (push A (push I (push J (push r (push z fun _ => seed)))))))))
    (by intros; simp only [exS,andS,pairS,symbolRecordAtS,push]) ?_ ?_
  · rintro p T _ ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,l⟩
    exact (successorDiagramRow H tw ia si T).mpr l.1
  · rintro p ⟨m,args,mw,⟨n,nw,ga⟩,pm⟩
    obtain ⟨T,_,rT⟩ := actualRankedRecord H hw ha lad tw ia si hA typeA hI tag zw mw cs
      (retype ga (fun _ u v => rankX u (typed ga v).2))
    refine ⟨T,fun S => ⟨?_,fun e => ⟨m,args,n,pm,mw,nw,ga,e.symm ▸ rT⟩⟩⟩
    rintro ⟨m',a',n',p',_,_,ga',sr⟩
    obtain ⟨e,e'⟩ := pairInj p' pm
    subst m'; subst a'
    have e := domEq H ga' ga
    subst n'
    exact rankedRecordUnique H mw cs tag sr rT

end IU4102.Native
