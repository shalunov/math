import IU4102ClosedOrdinalNames
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def RankedArgumentsMatch (E S T : V) : Prop :=
  ∀ k p, val S k p → ∃ q, val T k q ∧ LayoutEquivalent E p q

def RankedRecordOutput (w C L A I J r z seed m args T : V) (Dom : V → Prop) : Prop :=
  ∃ h F', TaggedField J r m seed h ∧ row C r h ∧ graph F' Dom (row C r) ∧
    (∀ k u, val F' k u ↔ Dom k ∧ RankedArgumentAt w L A I J r args k u) ∧
    ActualTupleOutput w C J r z h F' T

/-- The actual record is a successor code. Its integer header and
its arguments' individual source ranks and value classes are
retained, and absent arguments are represented by the same
distinguished header (so the empty tuple remains decodable). -/
theorem actualRankedRecord (H : ZF V)
    {w a L C E Q A I J i r z seed m args : V} {Dom : V → Prop}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : le i a) (si : succ r i) (hA : fam A (fun r => le r a))
    (typeA : ∀ r x, val A r x → row C r x) (hI : graph I (fun r => le r a) (el w))
    (tag : NumberedTagReadout w C E r J) (zw : z ∈ w) (mw : m ∈ w)
    (cs : row C r seed) (gS : graph args Dom (RankedCode C r)) :
    ∃ T, row C i T ∧ RankedRecordOutput w C L A I J r z seed m args T Dom := by
  have ra : le r a := .inl (subOfLe ha ia r (succMem si))
  obtain ⟨h,ch,eh⟩ := tag.total m seed mw cs
  obtain ⟨F',gF,eF⟩ := actualRankedArgumentGraph H hw ha lad tw ra hA typeA hI tag gS
  obtain ⟨T,wT⟩ := actualTupleOutput H hw zw ch tag gF
  exact ⟨T,(successorDiagramRow H tw ia si T).mpr wT.1,h,F',(eh h).mpr rfl,ch,gF,eF,wT⟩

theorem rankedArgumentGraphsMatch (H : ZF V)
    {w a L C E Q A I J r args args' F' G' : V} {D E' : V → Prop}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ra : le r a) (hA : fam A (fun r => le r a))
    (typeA : ∀ r x, val A r x → row C r x) (hI : graph I (fun r => le r a) (el w))
    (injI : inj I) (tag : NumberedTagReadout w C E r J)
    (gS : graph args D (RankedCode C r)) (gT : graph args' E' (RankedCode C r))
    (eF : ∀ k u, val F' k u ↔ D k ∧ RankedArgumentAt w L A I J r args k u)
    (eG : ∀ k v, val G' k v ↔ E' k ∧ RankedArgumentAt w L A I J r args' k v) :
    TupleFieldMatch E r F' G' ↔ RankedArgumentsMatch E args args' := by
  constructor
  · intro flow k p kp
    have cp := typed gS kp
    obtain ⟨u,_,eu⟩ := rankArgumentExists H hw ha lad tw ra hA typeA hI tag cp.2
    have fu := (eu u).mpr rfl
    obtain ⟨v,kv,uv⟩ := flow k u ((eF k u).mpr ⟨cp.1,p,kp,fu⟩)
    obtain ⟨_,q,kq,qv⟩ := (eG k v).mp kv
    exact ⟨q,kq,(rankArgumentExact H hw ha lad tw ra hA typeA hI injI tag cp.2 (typed gT kq).2 fu qv).mp uv⟩
  · intro flow k u ku
    obtain ⟨_,p,kp,pu⟩ := (eF k u).mp ku
    obtain ⟨q,kq,pq⟩ := flow k p kp
    have cq := typed gT kq
    obtain ⟨v,_,ev⟩ := rankArgumentExists H hw ha lad tw ra hA typeA hI tag cq.2
    have qv := (ev v).mpr rfl
    exact ⟨v,(eG k v).mpr ⟨cq.1,q,kq,qv⟩,
      (rankArgumentExact H hw ha lad tw ra hA typeA hI injI tag (typed gS kp).2 cq.2 pu qv).mpr pq⟩

/-- The record equality test is exactly the original one: identical
integer header, both positionwise containment directions and
the same source rank and equivalence class in each argument. -/
theorem actualRankedRecordKernel (H : ZF V)
    {w a L C E Q A I J i r z seed m n args args' T S : V} {D E' : V → Prop}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : le i a) (si : succ r i) (hA : fam A (fun r => le r a))
    (typeA : ∀ r x, val A r x → row C r x) (hI : graph I (fun r => le r a) (el w))
    (injI : inj I) (tag : NumberedTagReadout w C E r J) (zw : z ∈ w) (zz : void z)
    (cs : row C r seed) (gS : graph args D (RankedCode C r)) (gT : graph args' E' (RankedCode C r))
    (dw : ∀ k, D k → k ∈ w) (ew : ∀ k, E' k → k ∈ w)
    (left : RankedRecordOutput w C L A I J r z seed m args T D)
    (right : RankedRecordOutput w C L A I J r z seed n args' S E') :
    rel E i T S ↔ m = n ∧ RankedArgumentsMatch E args args' ∧ RankedArgumentsMatch E args' args := by
  obtain ⟨h,F',mh,hh,gF,eF,l⟩ := left
  obtain ⟨h',G',nh,hh',gG,eG,r'⟩ := right
  have ra : le r a := .inl (subOfLe ha ia r (succMem si))
  have eh : rel E r h h' ↔ m = n := (tag.exactRead m n seed seed h h' mh nh).trans
    (and_iff_left ((towerEquiv H tw lad ha ra).1 seed cs))
  refine (actualTupleKernel H hw zw zz ha lad tw ia si tag hh hh' gF gG dw ew l r').trans
    (and_congr eh (and_congr ?_ ?_))
  · exact rankedArgumentGraphsMatch H hw ha lad tw ra hA typeA hI injI tag gS gT eF eG
  · exact rankedArgumentGraphsMatch H hw ha lad tw ra hA typeA hI injI tag gT gS eG eF

end IU4102.Native
